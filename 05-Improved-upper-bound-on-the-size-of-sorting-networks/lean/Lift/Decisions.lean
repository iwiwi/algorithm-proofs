module

public import Lift.Trial

/-! # From rounded decisions to the all-width upper bound -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace StepCost

open Strip

/-- In addition to the row ranges, assume the existence of an accepted
trial with valid primitive enclosures for every density, split and row. -/
structure Decisions (w : Units) (T : Family) : Prop extends Rows T where
  trials : ∀ h p, 0<p → p≤1/2 → ∀ A, T h p A → ∀ d, 0≤d → d≤p →
    Nonempty (Trial w T h p d A)

theorem Decisions.grid {w : Units} {T : Family} (r : Decisions w T) : Grid w T := by
  refine ⟨r.toRows,?_⟩
  intro h p hp hp' A ha d hd hd'
  obtain ⟨x⟩ := r.trials h p hp hp' A ha d hd hd'
  exact ⟨_,_,_,_, x.exchange hp hp' hd hd' (r.range h p hp hp' A ha).1⟩

end StepCost

universe v

/-- An alternative interface. Reading the chosen prices, mixtures,
and trial inequalities is included in this reduction. Their existence
and the primitive enclosures are still external hypotheses. -/
theorem all_widths_of_decisions (h : ∃ w T, StepCost.Decisions w T) :
    ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ∃ g : List (Nat × Nat),
      (∀ p ∈ g, p.1 < p.2 ∧ p.2 < n) ∧
      (∀ m : Nat, n ≤ 2^m → 100*g.length ≤ 667*n*m + C*n) ∧
      ∀ (β : Type v) [LE β] [Std.IsLinearOrder β] (x : Nat → β),
        ∀ i j, i ≤ j → j < n → Ordered.run g x i ≤ Ordered.run g x j := by
  obtain ⟨w,T,r⟩ := h
  exact all_widths_of_grid ⟨w,T,r.grid⟩

end VariableTree.Analysis
