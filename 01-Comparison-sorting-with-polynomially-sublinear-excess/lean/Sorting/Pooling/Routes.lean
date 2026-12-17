module

public import Sorting.Pooling.Weights
public import Sorting.Pooling.Scatter

@[expose] public section

/-!
# The two endpoint searches as exact finite kernels
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open Crown (Request seen)
open scoped Classical

def width (h : ℝ) := 128*h
abbrev Start (h : ℝ) := Pt h × Choice (width h)
abbrev Tile (h : ℝ) := Bool × Pt h × Pt (width h)

structure Setup (Z h : ℝ) : Prop where
  scale : Scale Z
  hp : 0 < h
  tiny : h ≤ 1/10^36

variable {Z h N : ℝ} {A D : Type} [Fintype D]

def distribute (r : Request A N) (f : A → D) := scatter r.s f r.mass

theorem request_cap (r : Request A N) (f : A → D) :
    Capped (distribute r f) (1/4) := scatter_cap f r.mass_nn r.mass_bound

theorem request_value (r : Request A N) (f : A → D) (w : D → ℝ) :
    value w (distribute r f) = ∑ i ∈ r.s, r.mass i*w (f i) :=
  scatter_value _ _ _ _

theorem request_lb (r : Request A N) {i : A} (hi : i ∈ r.s) :
    2*r.lo i*(r.hi i-r.lo i)*r.fraction i/N^2 ≤ r.mass i := by
  have hn := r.np
  have hr := (r.frac i hi).1
  rw [Crown.Request.mass,Crown.coordinate,Crown.coordinate]
  field_simp
  linarith only [mul_nonneg (sq_nonneg (r.hi i-r.lo i)) hr]

def Usable (v : ℝ) := 9/1000 ≤ v ∧ v ≤ 496/1000
instance (v : ℝ) : Decidable (Usable v) := by unfold Usable;infer_instance

theorem Usable.pos {v : ℝ} (hv : Usable v) : 0 < v := by linarith only [hv.1]

namespace Setup
variable (s : Setup Z h)

theorem wp (s : Setup Z h) : 0 < width h := mul_pos (by norm_num) s.hp
theorem ws (s : Setup Z h) : width h ≤ 1/10^32 := by unfold width;linarith only [s.tiny]

def outer (s : Setup Z h) : Request (Pt h) 1 where
  s := univ.filter (fun p : Pt h => Usable p.x)
  lo := Pt.x
  hi := fun p => p.x+h
  np := zero_lt_one
  fraction := fun _ => 1
  ok := by
    intro p hp
    have hv := (mem_filter.mp hp).2
    exact ⟨p.nn s.hp,le_add_of_nonneg_right s.hp.le,by linarith only [hv.2,s.tiny]⟩
  frac := fun _ _ => ⟨zero_le_one,le_rfl⟩
  cap := by
    intro x
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le_one.mpr
    apply card_le_one.mpr
    intro i hi j hj
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    by_contra hne
    rcases Pt.distance s.hp hne with he|he
    · exact h₁.2.not_ge (he.trans h₂.1)
    · exact h₂.2.not_ge (he.trans h₁.1)

def inner (s : Setup Z h) {v : ℝ} (hv : Usable v) : Request (Choice (width h)) v where
  s := univ.filter (Admit Z v)
  lo := left
  hi := right
  np := hv.pos
  fraction := cost Z
  ok := by
    intro i hi
    have hh := (mem_filter.mp hi).2
    have he := bins_p i.2.1
    exact ⟨mul_nonneg he.le (i.2.2.nn s.wp),
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right s.wp.le) he.le,
      by linarith only [hh.2.2]⟩
  frac := fun _ hi => (mem_filter.mp hi).2.1.fee s.scale
  cap := unit_cap s.scale s.wp (fun _ hi => (mem_filter.mp hi).2)

def base (s : Setup Z h) := distribute s.outer id
def follow (s : Setup Z h) (p : Pt h) : Start h → ℝ :=
  if hv : Usable p.x then distribute (s.inner hv) (Prod.mk p) else 0
def second (s : Setup Z h) := move s.base s.follow

theorem outer_ok {p : Pt h} : p ∈ s.outer.s ↔ Usable p.x :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem inner_ok {v : ℝ} (hv : Usable v) {i : Choice (width h)} :
    i ∈ (s.inner hv).s ↔ Admit Z v i := mem_filter.trans (and_iff_right (mem_univ _))

theorem base_cap : Capped s.base (1/4) := request_cap _ _

theorem follow_cap (p : Pt h) : Capped (s.follow p) (1/4) := by
  rw [follow]
  split
  · exact request_cap _ _
  · constructor <;> simp

theorem kernel : Kernel s.follow := fun p => (s.follow_cap p).weaken (by norm_num)

theorem second_cap : Capped s.second (1/16) := by
  refine ⟨move_nn s.kernel s.base_cap.1,?_⟩
  unfold second move
  rw [sum_comm]
  have hh := sum_le_sum (s := univ) (fun p _ =>
    mul_le_mul_of_nonneg_left (s.follow_cap p).2 (s.base_cap.1 p))
  simp only [mul_sum] at hh
  rw [←sum_mul] at hh
  linarith only [hh,s.base_cap.2]

end Setup

end
end Sorting.Pooling.Fold
