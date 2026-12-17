module

public import Sorting.Rich

@[expose] public section

/-!
# A separated family gives enough usable blocks
-/

namespace Sorting.Lines
noncomputable section
open Finset
open scoped Classical

variable {α : Type}

structure Dense (R : ℕ) (g : ℝ) (s : Finset α) (f : α → ℝ) : Prop where
  long : 1000*g^6 ≤ R
  pop : 100*(R:ℝ) ≤ g^3*s.card
  sep : Spaced s f (g^2)
  loc : ∀ x ∈ s, (R:ℝ)/10 ≤ f x ∧ f x ≤ 3*R/10

def block (g : ℝ) (f : α → ℝ) (x : α) := ⌊f x/g^6⌋₊
def part (g : ℝ) (s : Finset α) (f : α → ℝ) (k : ℕ) :=
  s.filter fun x => block g f x = k
def rich (g : ℝ) (s : Finset α) (f : α → ℝ) :=
  (s.image (block g f)).filter fun k => g^3 ≤ ((part g s f k).card:ℝ)

variable {R H J k : ℕ} {g : ℝ} {s : Finset α} {f : α → ℝ}
  (h : Scale H J g) (hd : Dense R g s f)

include hd in
theorem Dense.bound (hg : 0 < g) {x : α} (hx : x ∈ part g s f k) :
    x ∈ s ∧ k*g^6 ≤ f x ∧ f x ≤ ((k:ℝ)+1)*g^6 := by
  obtain ⟨hs,rfl⟩ := mem_filter.mp hx
  have hp := (show (0:ℝ) ≤ R/10 by positivity).trans (hd.loc x hs).1
  have he := pow_pos hg 6
  exact ⟨hs,(le_div_iff₀ he).mp (Nat.floor_le (div_nonneg hp he.le)),
    (div_le_iff₀ he).mp (Nat.lt_floor_add_one _).le⟩

include hd in
theorem Dense.blocks (hg : 0 < g) :
    ((s.image (block g f)).card:ℝ)*g^6 ≤ 2*R := by
  have he := pow_pos hg 6
  have hh (i) (hi : i ∈ s.image (block g f)) : (0:ℝ) ≤ i ∧ (i:ℝ) ≤ R/g^6 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have hp := (show (0:ℝ) ≤ R/10 by positivity).trans (hd.loc x hx).1
    exact ⟨Nat.cast_nonneg _,(Nat.floor_le (div_nonneg hp he.le)).trans
      (div_le_div_of_nonneg_right (by linarith only [(hd.loc x hx).2,hp]) he.le)⟩
  have hv := mul_le_mul_of_nonneg_right (count_naturals (by positivity) hh) he.le
  rw [sub_zero,add_mul,div_mul_cancel₀ _ he.ne'] at hv
  linarith only [hv,hd.long,he]

theorem part_sub (g : ℝ) (s : Finset α) (f : α → ℝ) (k : ℕ) :
    part g s f k ⊆ s := filter_subset _ _

include h hd in
theorem rich_count : 40*(R:ℝ) ≤ g^7*(rich g s f).card := by
  have hp := h.pos
  have he (k : ℕ) : ((part g s f k).card:ℝ) ≤ 2*g^4 := by
    have hh := (hd.sep.sub (part_sub g s f k)).pack (sq_pos_of_pos hp)
      (show (k:ℝ)*g^6 ≤ ((k:ℝ)+1)*g^6 by linarith only [pow_pos hp 6])
      (fun _ hx => (hd.bound hp hx).2)
    apply hh.trans
    rw [show ((k:ℝ)+1)*g^6 - k*g^6 = g^4*g^2 by ring,mul_div_cancel_right₀ _
      (sq_pos_of_pos hp).ne']
    linarith only [h.large (show 0 < 4 by decide)]
  have hh := rich_bound (w := fun k => ((part g s f k).card:ℝ))
    (u := s.image (block g f)) (pow_pos hp 3).le (fun k _ => he k)
  have hv := card_eq_sum_card_fiberwise (f := block g f) (s := s) (t := s.image (block g f))
    (fun _ hx => mem_image_of_mem _ hx)
  have hr : (s.card:ℝ) = ∑ k ∈ s.image (block g f), ((part g s f k).card:ℝ) := by
    simpa only [Nat.cast_sum] using! congrArg (fun i : ℕ => (i:ℝ)) hv
  change _ ≤ _ + ((rich g s f).card:ℝ)*(2*g^4) at hh
  rw [← hr] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (pow_pos hp 3).le,hd.blocks hp,hd.pop,
    Nat.cast_nonneg (α := ℝ) R]

include h hd in
theorem rich_cloud (hk : k ∈ rich g s f) : Cloud H J (8/g^2) (part g s f k) f := by
  apply h.cloud (mem_filter.mp hk).2 (hd.sep.sub (part_sub _ _ _ _))
  intro x hx y hy
  have hx' := hd.bound h.pos hx
  have hy' := hd.bound h.pos hy
  rw [abs_le]
  constructor <;> linarith only [hx'.2.1,hx'.2.2,hy'.2.1,hy'.2.2]

include h hd in
theorem active_speed {v : Finset ℕ} (hs : v ⊆ speeds H) (hv : H ≤ 100*v.card) :
    ∃ i ∈ v, ∃ t : Finset ℕ, 20*(R:ℝ) ≤ g^7*t.card ∧
      ∀ k ∈ t, k ∈ rich g s f ∧ Works H J (part g s f k) f i := by
  have hp : v.Nonempty := card_pos.mp (by have := h.hp;omega)
  obtain ⟨i,hi,he⟩ := common_column (u := rich g s f)
    (fun k i => Works H J (part g s f k) f i) hp
    (fun _ hk => h.majority (rich_cloud h hd hk) hs hv)
  let t := (rich g s f).filter fun k => Works H J (part g s f k) f i
  have he' : ((rich g s f).card:ℝ) ≤ 2*t.card := by exact_mod_cast he
  exact ⟨i,hi,t,by linarith only [rich_count h hd,mul_le_mul_of_nonneg_left he' (pow_pos h.pos 7).le],
    fun _ hk => mem_filter.mp hk⟩

end
end Sorting.Lines
