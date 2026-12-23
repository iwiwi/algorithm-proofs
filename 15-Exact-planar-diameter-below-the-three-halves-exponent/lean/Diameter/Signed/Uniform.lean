module

public import Diameter.Machine.RunSigned

@[expose] public section

/-!
# Uniform time for the signed algorithm
-/

namespace Diameter.Instance

open Planar.QCircuit Analysis Signed

variable {n h f : Nat} (g : Instance n h f) (l : g.Directed)

open Machine

def directedBound (N : Nat) :=
  peakUpTo (fun i => peakUpTo (fun j => peakUpTo (totalBound i j) (6*N+1)) (6*N)) N

theorem boundedD (l : g.Support) {N : Nat} (a : n ≤ N) : totalBound n h f ≤ directedBound N := by
  have j : h ≤ 6*N := by
    by_cases p : h = 0
    · rw [p]; exact Nat.zero_le _
    exact Nat.le_trans (g.sizeD l (Nat.pos_of_ne_zero p)) (Nat.mul_le_mul_left _ a)
  have t : f ≤ 6*N+1 := by have := l.euler; have := g.positiveD l; omega
  let row (i j) := peakUpTo (totalBound i j) (6*N+1)
  exact Nat.le_trans (covers (totalBound n h) t)
    (Nat.le_trans (covers (row n) j) (covers (fun i => peakUpTo (row i) (6*N)) a))

theorem signed_uniform {p : Code} {r : Nat} (ev : Reports p r)
    (N : Nat) (cut : ∀ {i}, N ≤ i → enough i) :
    ∃ C : Nat, 0 < C ∧
      ∀ {n h f : Nat} (g : Instance n h f), g.Directed →
        ∃ (d : Int) (xs : List Int) (t : Nat),
          Machine.Runs p g.input (.pair (.int d) (.seq (xs.map Word.int))) t ∧
          IsReport g.arcs d xs ∧ Within n g.ceiling C t := by
  refine ⟨constant r (directedBound N),positive_constant ..,?_⟩
  intro n h f g l
  refine ⟨_,_,_,ev g l,g.correctD l,bounds r (g.positiveD l.support) ?_ ?_⟩
  · intro big
    exact (g.largeD l big).lift (capacious big).two (by
      unfold Divide.expansionBudget timeBudget
      scale_cases (base n) g.ceiling <;> decide)
  intro big
  have small : n ≤ N := Nat.le_of_lt (Nat.lt_of_not_ge (fun p => big (cut p)))
  exact Nat.le_trans (g.smallD l big) (g.boundedD l.support small)

end Diameter.Instance
