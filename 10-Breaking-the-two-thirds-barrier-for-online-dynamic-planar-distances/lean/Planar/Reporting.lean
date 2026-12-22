module
public import Planar.Columns

@[expose] public section
namespace Planar.Reporting
open Planar.Credit Planar.Columns

def NoFour (p : Nat → Prop) (n : Nat) :=
  ∀ i j k l, i < j → j < k → k < l → l < n →
    ¬ ((p i ↔ p k) ∧ (p j ↔ p l) ∧ ¬ (p i ↔ p j))

def Circular (F : Nat → Int) (n : Nat) :=
  ∀ u, NoFour (fun i => F i ≤ u) n

def Least (F : Nat → Int) (n p : Nat) :=
  p < n ∧ ∀ i, i < n → F p ≤ F i

/-- Any one global minimizing position suffices, even in the presence
    of many separated equalities at a threshold. -/
theorem hidden_min {n x y s p : Nat} {F : Nat → Int}
    (cyclic : Circular F n) (chosen : Least F n p)
    (left : x ≤ s) (right : s ≤ y) (top : y < n)
    (a : F s < F x) (b : F s < F y) : x < p ∧ p < y := by
  have q := chosen.2 s (by omega)
  have h := chosen.1
  have c := cyclic (F s)
  have lt : x < s := by
    by_cases eq : x = s
    · rw [eq] at a; omega
    · omega
  have gt : s < y := by
    by_cases eq : y = s
    · rw [eq] at b; omega
    · omega
  constructor
  · by_cases e : p = x
    · rw [e] at q; omega
    by_cases t : p < x
    · have := c p x s y t lt gt top
      omega
    · omega
  · by_cases e : p = y
    · rw [e] at q; omega
    by_cases t : y < p
    · have := c x s y p lt gt t h
      omega
    · omega

end Planar.Reporting
