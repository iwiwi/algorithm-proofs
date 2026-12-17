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

inductive Tree (n : ℕ) where
  | leaf (labels : Equiv.Perm (Fin n))
  | compare (i j : Fin n) (different : i ≠ j) (yes no : Tree n)

variable {n : ℕ}

def Tree.height : Tree n → ℕ
  | .leaf _ => 0
  | .compare _ _ _ yes no => max yes.height no.height + 1

def Tree.run {α : Type u} [LinearOrder α] (x : Fin n → α) :
    Tree n → Equiv.Perm (Fin n)
  | .leaf labels => labels
  | .compare i j _ yes no => if x i < x j then yes.run x else no.run x

def Sorts (t : Tree n) : Prop :=
  ∀ {α : Type u} [LinearOrder α] (x : Fin n → α), Function.Injective x →
    StrictMono (fun k => x (t.run x k))

def Question : Prop :=
  ∃ ε C : ℝ, ∃ n₀ : ℕ, 0 < ε ∧ ε < 1 ∧ 0 < C ∧
    ∀ n : ℕ, n₀ ≤ n → ∃ t : Tree n, Sorts.{u} t ∧
      (t.height : ℝ) ≤ (⌈Real.logb 2 (n.factorial:ℝ)⌉₊:ℝ) + C*(n:ℝ)^(1-ε)

end ComparisonSorting
