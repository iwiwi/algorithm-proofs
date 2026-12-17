module

public import Sorting.Variance

@[expose] public section

/-!
# All phases are covered at all but a bounded number of speeds
-/

namespace Sorting.Lines
noncomputable section
open Finset
open scoped Classical

variable {α : Type}

/-- A single speed should work for an arbitrary translate of the progression. -/
def Works (H J : ℕ) (s : Finset α) (f : α → ℝ) (i : ℕ) : Prop :=
  ∀ a : ℝ, ∃ x ∈ s, ∃ z : ℤ, |(i:ℝ)*f x - (a + H*(z:ℝ))| ≤ 2*J

def bad (H J : ℕ) (s : Finset α) (f : α → ℝ) :=
  (speeds H).filter fun i => ¬Works H J s f i

variable {H J i : ℕ} {s : Finset α} {f : α → ℝ} {ε : ℝ}

theorem hit_of_miss {a : ℝ} {b : ℤ} (hj : 0 < J) (hb : b ∈ window H J a)
    (hm : ∀ x ∈ s, ∀ z : ℤ, 2*(J:ℝ) < |(i:ℝ)*f x - (a + H*(z:ℝ))|) :
    hits H J s f i b = 0 := by
  apply sum_eq_zero
  intro x hx
  apply ite_eq_right
  intro h
  obtain ⟨k,hk,he⟩ := mem_image.mp hb
  obtain ⟨l,hl,he'⟩ := mem_image.mp h
  obtain ⟨z,h₁,h₂⟩ := res_rel (he.trans he'.symm)
  apply not_le_of_gt (hm x hx z)
  have hk' := Nat.cast_lt (α := ℝ) |>.mpr (mem_range.mp hk)
  have hl' := Nat.cast_lt (α := ℝ) |>.mpr (mem_range.mp hl)
  have hJ : (1:ℝ) ≤ J := by exact_mod_cast hj
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hk',hl',hJ,Nat.cast_nonneg (α := ℝ) k,
    Nat.cast_nonneg (α := ℝ) l]

theorem dev_bad (h : Cloud H J ε s f) (hm : ¬Works H J s f i) :
    (J:ℝ)*((s.card:ℝ)*J)^2 ≤ dev H J s f i := by
  unfold Works at hm
  push Not at hm
  obtain ⟨a,ha⟩ := hm
  have he := sum_le_sum_of_subset_of_nonneg (window_sub h.hp J a)
    (f := fun b => ((H:ℝ)*hits H J s f i b - (s.card:ℝ)*J)^2) (fun _ _ _ => sq_nonneg _)
  apply le_trans _ he
  apply le_trans _ (size_le_sum (s := window H J a) (c := ((s.card:ℝ)*J)^2) _)
  · rw [window_card h.small]
  intro b hb
  rw [hit_of_miss h.pos hb ha]
  simp

theorem bad_count (h : Cloud H J ε s f) :
    ((bad H J s f).card:ℝ)*J ≤ 4*ε*(H:ℝ)^2 := by
  have hp : 0 < (J:ℝ) := Nat.cast_pos.mpr h.pos
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos (mul_pos h.nonempty hp))).mp
  rw [mul_assoc ((bad H J s f).card:ℝ)]
  apply le_trans _ (variance h)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show bad H J s f ⊆ speeds H from filter_subset _ _) (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  apply size_le_sum
  intro i hi
  exact dev_bad h (mem_filter.mp hi).2

end
end Sorting.Lines
