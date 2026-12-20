module

public import Lift.RoundedBar

/-! # The actual enclosures of ln 2 and integer range reduction -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Fixed

/-- Each endpoint is taken from the integer recurrence, with one unit
added for the upper remainder. -/
theorem base42 :
    ofRat (3048493539136/4398046511104)≤ln 2 ∧
    ln 2≤ofRat (3048493539167/4398046511104) := by
  have h := direct42 8796093022208 (by decide) rfl (by decide) (by decide)
  have h₀ : read 4398046511104 8796093022208=2 := by decide +kernel
  have h₁ : (logDirect 4398046511104 8796093022208).lo=3048493539136 := by decide +kernel
  have h₂ : (logDirect 4398046511104 8796093022208).hi+1=3048493539167 := by decide +kernel
  dsimp only at h
  rw [h₀,h₁,h₂] at h
  exact h

theorem base55 :
    ofRat (24973259072661434/36028797018963968)≤ln 2 ∧
    ln 2≤ofRat (24973259072661440/36028797018963968) := by
  have h := horner55 72057594037927936 (by decide) rfl (by decide) (by decide)
  have h₀ : read 36028797018963968 72057594037927936=2 := by decide +kernel
  have h₁ : (logHorner 36028797018963968 72057594037927936).lo=24973259072661434 :=
    by decide +kernel
  have h₂ : (logHorner 36028797018963968 72057594037927936).hi+1=24973259072661440 :=
    by decide +kernel
  dsimp only at h
  rw [h₀,h₁,h₂] at h
  exact h

theorem shifted {x L H l h : Rat} (n : Nat) (hp : 0<x)
    (ell : ofRat L≤ln 2 ∧ ln 2≤ofRat H)
    (range : ofRat l≤ln (x*2^n) ∧ ln (x*2^n)≤ofRat h) :
    ofRat (l-(n:Rat)*H)≤ln x ∧ ln x≤ofRat (h-(n:Rat)*L) := by
  have h₀ := mul_le_left ell.1 (embed_nn (rat_natCast_nonneg n))
  have h₁ := mul_le_left ell.2 (embed_nn (rat_natCast_nonneg n))
  rw [ln_mul hp (rat_pow_pos (by decide) n),ln_pow (by decide),scale_eq] at range
  simp only [ofRat_sub,embed_mul];grind

end Fixed

end VariableTree.Analysis
