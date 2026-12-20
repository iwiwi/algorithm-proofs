module

public import Lift.ParentPrice

/-! # Allocating the two component prices -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace StepCost

open Strip

variable {x y : Rat}

private theorem cross {a b c d : Rat} (hb : 0<b) (hd : 0<d)
    (h : a*d≤c*b) : a/b≤c/d := by
  apply (rat_div_le_iff hb).mpr
  apply Rat.le_of_mul_le_mul_right _ hd
  have he : c/d*d=c := rat_div_mul_cancel (Rat.ne_of_gt hd)
  rw [show c/d*b*d=c/d*d*b by grind,he]
  exact h

theorem piece_mono (hx : 0≤x) (h : x≤y) : piece x ≤ piece y := by
  unfold piece
  apply cross <;> grind

private theorem sq_pos (hx : 0≤x) : 0<(1+x)^2 := by
  have h : 0<1+x := by grind
  have := rat_mul_pos h h
  grind

theorem shape_mono (hx : 0≤x) (h : x≤y) (hy : y≤1) :
    shape x ≤ shape y := by
  unfold shape
  have hxy := Rat.mul_le_mul_of_nonneg_left hy hx
  have h₀ := Rat.mul_nonneg (show 0≤y-x by grind) (show 0≤1-x*y by grind)
  exact cross (sq_pos hx) (sq_pos (Rat.le_trans hx h)) (by grind)

theorem bend_mono (hx : 0≤x) (h : x≤y) (hy : y≤1) :
    ln (bend x) ≤ ln (bend y) := by
  have hf := Rat.mul_nonneg (show 0≤y-x by grind) (show 0≤9-x-y by grind)
  have hh : bend x ≤ bend y := by unfold bend; grind
  exact ln_mono (by have := (bend_bounds hx (Rat.le_trans h hy)).1;grind) hh

/-- Fraction assigned to the ray whose price on the same side is
four times its price on the other side. This uses the rounded z. -/
def fraction (z : Rat) :=
  4*((1+z)^2-1)/(3*((1+z)^2+4))

theorem sq_bounds (hx : 0≤x) (hx' : x≤1) :
    1≤(1+x)^2 ∧ (1+x)^2≤4 := by
  have := Rat.mul_nonneg hx hx
  have := Rat.mul_le_mul_of_nonneg_left hx' hx
  grind

theorem fraction_range (hx : 0≤x) (hx' : x≤1) :
    0≤fraction x ∧ fraction x≤1 := by
  obtain ⟨h₁,h₂⟩ := sq_bounds hx hx'
  have hp : 0<3*((1+x)^2+4) := by grind
  exact ⟨rat_div_nonneg (by grind) hp,(rat_div_le_iff hp).mpr (by grind)⟩

theorem fraction_identity (hx : 0≤x) :
    (1+3*fraction x)*(x+shape x)=5*x ∧
    (4-3*fraction x)*(x+shape x)=5*shape x := by
  have h₁ := sq_pos hx
  have h₂ : 0<3*((1+x)^2+4) := by grind
  have h₃ : fraction x*(3*((1+x)^2+4)) = 4*((1+x)^2-1) :=
    rat_div_mul_cancel (Rat.ne_of_gt h₂)
  have h₄ : shape x*((1+x)^2)=4*x := rat_div_mul_cancel (Rat.ne_of_gt h₁)
  have h₅ : (1+3*fraction x)*(x+shape x)=5*x := by
    have hh : (1+3*fraction x)*(x+shape x)*((1+x)^2) = 5*x*((1+x)^2) := by
      rw [Rat.mul_assoc,show (x + shape x)*(1+x)^2=x*((1+x)^2+4) by grind]
      have := congrArg (fun t : Rat => x*t) h₃
      grind
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by grind) h₁)
      (Rat.le_of_mul_le_mul_right (by grind) h₁)
  exact ⟨h₅,by grind⟩

end StepCost

end VariableTree.Analysis
