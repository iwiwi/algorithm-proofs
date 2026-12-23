module

public import Std

@[expose] public section

/-!
One-based closed rectangles on permutations and the strict LIS specification.
-/

namespace RangeLIS

/-- A point carries an index and its value. -/
structure Point where
  x : Nat
  y : Nat

/-- Closed ranges of indices and values, respectively. -/
structure Rect where
  l : Nat
  r : Nat
  a : Nat
  b : Nat

/-- Membership includes all four sides. -/
def Rect.contains (q : Rect) (p : Point) : Prop :=
  q.l ≤ p.x ∧ p.x ≤ q.r ∧ q.a ≤ p.y ∧ p.y ≤ q.b

/-- A permutation of the first n positive integers, given in index order. -/
def Permutation (n : Nat) (A : List Nat) :=
  A.Perm ((List.range n).map Nat.succ)

/-- Attach the original one-based indices. -/
def points (A : List Nat) : List Point :=
  A.zipIdx 1 |>.map fun (y, x) => ⟨x, y⟩

/-- The answer is attained, and bounds all strictly increasing sublists.
A sublist keeps the input order and need not be contiguous. -/
def Exact (P : List Point) (q : Rect) (k : Nat) : Prop :=
  let good := fun T : List Point =>
    T.Sublist P ∧ (∀ p ∈ T, q.contains p) ∧ T.Pairwise (fun u v => u.y < v.y)
  (∃ T, good T ∧ T.length = k) ∧ (∀ T, good T → T.length ≤ k)

end RangeLIS
