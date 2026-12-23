module

public import Std

@[expose] public section
namespace Inv

/-- Ordered pairs of list positions, earlier first, satisfying the test on the two values. -/
def pairs {α : Type} (p : α → α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => xs.countP (p x) + pairs p xs

/-- The number of strict inversions. -/
def count (xs : List Nat) := pairs (fun x y => decide (y < x)) xs

/-- A batch may be compared with an entire later batch. -/
def cross {α : Type} (p : α → α → Bool) : List α → List α → Nat
  | [], _ => 0
  | x :: xs, ys => ys.countP (p x) + cross p xs ys

theorem pairs_append {α : Type} (p : α → α → Bool) (xs ys : List α) :
    pairs p (xs ++ ys) = pairs p xs + pairs p ys + cross p xs ys := by
  induction xs with
  | nil => simp [pairs, cross]
  | cons x xs ih =>
    simp only [List.cons_append, pairs, List.countP_append, ih, cross]
    omega

theorem cross_rectangle {α : Type} (a b : α → Bool) (xs ys : List α) :
    cross (fun x y => a x && b y) xs ys = xs.countP a * ys.countP b := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    cases ha : a x <;> simp [cross, ha, ih, Nat.add_mul, Nat.add_comm]

end Inv
