module

public import Inv.Split

@[expose] public section
namespace Inv

/-- Subsequence whose current value is at least the split. -/
def high (a : Nat) (xs : List Nat) := xs.filter (fun x => decide (a ≤ x))

/-- Subsequence whose current value is less than the split. -/
def low (a : Nat) (xs : List Nat) := xs.filter (fun x => decide (x < a))

/-- Pairs whose earlier member goes to the high side and later member to the low side. -/
def toll (a : Nat) := pairs (fun x y => decide (a ≤ x) && decide (y < a))

@[simp] theorem high_append (a : Nat) (xs ys : List Nat) :
    high a (xs ++ ys) = high a xs ++ high a ys := List.filter_append _ _
@[simp] theorem low_append (a : Nat) (xs ys : List Nat) :
    low a (xs ++ ys) = low a xs ++ low a ys := List.filter_append _ _

theorem length_split (a : Nat) (xs : List Nat) :
    (low a xs).length + (high a xs).length = xs.length := by
  induction xs with
  | nil => simp [low, high]
  | cons x xs ih =>
    unfold low high at *
    by_cases hx : x < a
    · simp [hx, Nat.not_le_of_gt hx]; omega
    · simp [hx, Nat.le_of_not_gt hx]; omega

theorem toll_append (a : Nat) (xs ys : List Nat) :
    toll a (xs ++ ys) = toll a xs + toll a ys + (high a xs).length * (low a ys).length := by
  unfold toll
  rw [pairs_append, cross_rectangle]
  simp only [List.countP_eq_length_filter, high, low]

theorem binary (a : Nat) (xs : List Nat) :
    count xs = toll a xs + count (low a xs) + count (high a xs) := by
  unfold count low high toll
  rw [pair_filter, pair_filter, Nat.add_assoc]
  let f := fun (i x y : Nat) =>
    if i = 0 then decide (x < a) && (decide (y < x) && decide (y < a))
    else decide (a ≤ x) && (decide (y < x) && decide (a ≤ y))
  have hp := pairs_split (fun (x y : Nat) => decide (y < x))
    (fun x y => decide (a ≤ x) && decide (y < a)) f 2 xs
  have h : ∀ x ∈ xs, ∀ y ∈ xs,
      bit (decide (y < x)) = bit (decide (a ≤ x) && decide (y < a)) +
        total 2 (fun i => bit (f i x y)) := by
    intro x _ y _
    by_cases h1 : x < a <;> by_cases h2 : y < a <;> by_cases h3 : y < x <;>
      simp [total, f, bit, List.range_succ, h1, h2, h3, show a ≤ x ↔ ¬ x < a by omega,
        show a ≤ y ↔ ¬ y < a by omega] <;> omega
  simpa [total, f, List.range_succ] using hp h

theorem pairs_le {α : Type} (p : α → α → Bool) (xs : List α) :
    pairs p xs ≤ xs.length * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h := List.countP_le_length (p := p x) (l := xs)
    rw [pairs, List.length_cons, Nat.succ_mul, Nat.mul_succ]
    omega

theorem count_le (xs : List Nat) : count xs ≤ xs.length * xs.length := pairs_le _ _

theorem toll_le (a : Nat) (xs : List Nat) : toll a xs ≤ xs.length * xs.length := pairs_le _ _

theorem count_map_const (xs : List Nat) (c : Nat) :
    count (xs.map (fun _ => c)) = 0 := by
  unfold count
  induction xs <;> simp_all [pairs]

end Inv
