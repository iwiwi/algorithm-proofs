module

public import Lift.BoxProof

/-! # An all-width theorem with a finite numerical hypothesis -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep

/-- The data of the two-variable inequality consist of a finite
rational price table, 241 intervals and one finite tree per
interval, history and orientation. A separate grid for the interval
endpoints is allowed. Evaluation of the table uses its own grid. -/
structure Checks (A : Data) where
  knots : Fin 241 → Rat
  start : knots 0=1
  finish : knots 240=65
  ordered : ∀ i : Fin 240, knots i.castSucc≤knots i.succ
  z : Rat
  last : 1≤65*z
  regular : ∀ (i : Fin 240) h r,
    Tree A h false r (slab (knots i.castSucc) (knots i.succ)) (fun _ => True)
  terminal : ∀ h r, Tree A h true r (slab 0 z) (fun _ => True)

theorem Checks.coverage {A : Data} (z : Checks A) :
    ∃ w, Nonempty (Certificate w A.sheet) := by
  obtain ⟨w,hw⟩ := Scales.exist
  exact ⟨w,⟨⟨z.knots,z.start,z.finish,z.ordered,z.z,z.last,
    fun i h r => (z.regular i h r).read hw,fun h r => (z.terminal h r).read hw⟩⟩⟩

end Boxes

universe v

/-- It suffices to supply finitely many endpoint tests, involving
only rational operations and logarithms at rational arguments.
This theorem does not verify the actual C++ computations. -/
theorem all_widths_of_boxes (h : ∃ A, Nonempty (Boxes.Checks A)) :
    ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ∃ g : List (Nat × Nat),
      (∀ p ∈ g, p.1 < p.2 ∧ p.2 < n) ∧
      (∀ m : Nat, n ≤ 2^m → 100*g.length ≤ 667*n*m + C*n) ∧
      ∀ (β : Type v) [LE β] [Std.IsLinearOrder β] (x : Nat → β),
        ∀ i j, i ≤ j → j < n → Ordered.run g x i ≤ Ordered.run g x j := by
  obtain ⟨A,⟨c⟩⟩ := h
  obtain ⟨w,r⟩ := c.coverage
  exact all_widths_of_certificate ⟨w,A.sheet,r⟩

end VariableTree.Analysis
