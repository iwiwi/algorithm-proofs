module

public import Lift.Values

/-! # The all-width conclusion from the numerical grid inequalities -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Strip

/-- The estimates on the original rows imply the normalized plane
conditions. This includes constant children and the two orientations
at one half. All powers needed for the uniform error are integral. -/
theorem tables_of_grid {R : Nat} (hr : 512≤R) {w : Units} {T : Family}
    (g : Grid w T) : Tables R (physical w T) := by
  refine ⟨fun _ _ hp hq _ ha => g.toRows.floor hp hq ha,?_,?_⟩
  · intro h p hp hq
    obtain ⟨a,ha,_,hf⟩ := g.toRows.free w h hp hq
    exact ⟨a,ha,hf⟩
  intro h p hp hq A ha d hd hd' hd''
  change Covered R w T h p d A
  by_cases he : light p≤eta R
  · exact negligible g.toRows hr hp hq he ha hd hd' hd''
  obtain ⟨A,hf,rfl⟩ := ha
  cases hf with
  | constant hc =>
    have := eta_pos R
    unfold light at he;split at he <;> grind
  | direct h₀ h₁ ht => exact standard g hr h₀ h₁ ht hd hd'
  | reverse h₀ h₁ ht =>
    have hr' := covered_flip (standard g hr h₀ h₁ ht hd hd'')
    rw [twice,← convert_flip,show 1-(1-p)=p by grind] at hr'
    exact hr'

end Strip

universe v

/-- The proof takes as its sole external input a solution of the
density and split inequalities in the units of the numerical lemma.
Appendix A uses the supplied data and integer checkers to obtain one. -/
theorem all_widths_of_grid (h : ∃ w T, Strip.Grid w T) :
    ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ∃ g : List (Nat × Nat),
      (∀ p ∈ g, p.1 < p.2 ∧ p.2 < n) ∧
      (∀ m : Nat, n ≤ 2^m → 100*g.length ≤ 667*n*m + C*n) ∧
      ∀ (β : Type v) [LE β] [Std.IsLinearOrder β] (x : Nat → β),
        ∀ i j, i ≤ j → j < n → Ordered.run g x i ≤ Ordered.run g x j := by
  obtain ⟨w,T,hg⟩ := h
  exact all_widths ⟨_,Strip.tables_of_grid (by have := ReserveLiftRate.R0_ge_const;omega) hg⟩

end VariableTree.Analysis
