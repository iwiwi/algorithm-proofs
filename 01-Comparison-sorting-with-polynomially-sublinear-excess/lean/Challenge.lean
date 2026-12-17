module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# The comparison-sorting question

This file uses only Mathlib. A leaf lists the labels in order, mapping each
position to its label. Each internal node compares two distinct labels.
-/

namespace ComparisonSorting
universe u

/-- A finite adaptive decision tree on n labels. A leaf maps positions to labels
by a permutation. A comparison names two distinct labels and its two subtrees. -/
inductive Tree (n : ℕ) where
  | leaf (labels : Equiv.Perm (Fin n))
  | compare (i j : Fin n) (different : i ≠ j) (yes no : Tree n)

variable {n : ℕ}

/-- Maximum number of comparisons on a root-to-leaf path, including paths
that cannot occur on a valid input. -/
def Tree.height : Tree n → ℕ
  | .leaf _ => 0
  | .compare _ _ _ yes no => max yes.height no.height + 1

/-- Follow the first subtree exactly when the key of i is less than the key
of j. Return the permutation at the reached leaf. -/
def Tree.run {α : Type u} [LinearOrder α] (x : Fin n → α) :
    Tree n → Equiv.Perm (Fin n)
  | .leaf labels => labels
  | .compare i j _ yes no => if x i < x j then yes.run x else no.run x

/-- For every assignment of distinct keys from a linear order, the output
lists the labels in strictly increasing order of their keys. -/
def Sorts (t : Tree n) : Prop :=
  ∀ {α : Type u} [LinearOrder α] (x : Fin n → α), Function.Injective x →
    StrictMono (fun k => x (t.run x k))

/-- A single positive constant works for every input size. The tree is fixed
before the keys are chosen. Its worst-case excess above the unrounded binary
logarithm of n factorial is bounded by C times n to the power 1 − 1/40022. -/
theorem live_solution :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ t : Tree n, Sorts.{u} t ∧
      (t.height:ℝ) ≤ Real.logb 2 (n.factorial:ℝ) +
        C*(n:ℝ)^(1-1/40022 : ℝ) := by
  sorry

end ComparisonSorting
