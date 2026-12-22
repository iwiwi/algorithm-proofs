module

public import Std

@[expose] public section

/-! Exact range mode. Positions are 0-based and intervals are half open.
    [l,r) in this file denotes [l+1,r] in the problem. -/
namespace RangeMode

def IsMode {α : Type} [DecidableEq α] (xs : List α) (x : α) : Prop :=
  x ∈ xs ∧ ∀ y, xs.count y ≤ xs.count x

def slice {α : Type} (xs : List α) (l r : Nat) : List α :=
  (xs.drop l).take (r - l)

def Exact {α : Type} [DecidableEq α] (A : List α) (l r : Nat) (x : α) : Prop :=
  l < r ∧ r ≤ A.length ∧ IsMode (slice A l r) x

theorem slice_length {α : Type} {A : List α} {l r : Nat} (h : r ≤ A.length) :
    (slice A l r).length = r - l := by
  simp [slice, Nat.min_eq_left (Nat.sub_le_sub_right h l)]

theorem slice_append {α : Type} (A : List α) {l m r : Nat} (hl : l ≤ m) (hr : m ≤ r) :
    slice A l m ++ slice A m r = slice A l r := by
  have e : A.drop m = (A.drop l).drop (m-l) := by
    rw [List.drop_drop, Nat.add_sub_of_le hl]
  unfold slice
  rw [e, List.take_add.symm]
  congr 1
  omega

theorem mode_of_positive {α : Type} [DecidableEq α] {xs : List α} {x : α}
    (h : 0 < xs.count x) (b : ∀ y, xs.count y ≤ xs.count x) : IsMode xs x :=
  ⟨List.count_pos_iff.mp h, b⟩

theorem mode_exists {α : Type} [DecidableEq α] (xs : List α) (h : xs ≠ []) :
    ∃ x, IsMode xs x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases he : xs = []
    · subst xs
      exact ⟨a, by simp [IsMode, List.count_cons]; intro y; split <;> omega⟩
    obtain ⟨x, hx, hb⟩ := ih he
    by_cases ha : xs.count x ≤ xs.count a + 1
    · refine ⟨a, List.mem_cons_self, ?_⟩
      intro y
      by_cases hya : y = a
      · subst y; exact Nat.le_refl _
      · simpa [List.count_cons, Ne.symm hya] using Nat.le_trans (hb y) ha
    · have hax : a ≠ x := by intro h; subst x; omega
      refine ⟨x, List.mem_cons_of_mem a hx, ?_⟩
      intro y
      by_cases hya : y = a
      · subst y
        simp [hax]
        omega
      · simpa [List.count_cons, Ne.symm hya, hax] using hb y

end RangeMode
