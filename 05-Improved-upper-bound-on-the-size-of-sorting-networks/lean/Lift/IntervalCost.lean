module

public import Lift.FirstTerm

/-! # From endpoint bounds to the normalized parent split cost -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace StepCost

open SmallRatio

/-- The ratio used in a separated box. A direct bound includes the
zero convention. The second case performs the actual eight-term
integer recurrence on a rounded magnitude. -/
inductive Ratio : Rat → Bool → QReal → Prop
  | direct {u : Rat} {neg : Bool} {c : QReal} (h : Support u neg c) : Ratio u neg c
  | series (n U : Nat) (neg : Bool) (hu : 0<U) (hn : 128*n≤U) :
      Ratio ((n:Rat)/U) neg (ofRat ((integerBound n U neg : Rat)/U))

/-- Sufficient tests on the constants returned for a rectangle.
The parameter p is an actual density in it and t=d/p.
For separated boxes a,b are the inward p,t endpoints, l the lower
p endpoint, k a lower bound on p/H, u the lower magnitude of the
signed argument and c a lower bound on the divergence ratio.
The three contributions below may be rounded down. -/
inductive Estimate (p t : Rat) (i : QReal) : Prop
  | zero (hi : i≤0)
  | terms {a b l u : Rat} {neg : Bool} {k f g w c : QReal}
      (near : Near p t a b neg) (hl : 0≤l) (hl' : l≤p)
      (hk : k*HRat p ≤ ofRat p)
      (hf : f ≤ k*rel (1-b) a ∨ ∃ y Z, Alternative p b l y Z f)
      (hg : g ≤ k*rel b (1-a))
      (hr : u*((1-l)*(1-l)) ≤ delta a b neg*l) (hc : Ratio u neg c)
      (hw : w ≤ k*(ofRat (delta a b neg)*c))
      (total : 2*i≤f+2*g+w)

variable {p t : Rat} {i : QReal}

/-- The endpoint tests imply the claimed bound on the split cost.
In particular no positivity of the lower endpoint of a p interval
is needed, only positivity of the actual p. -/
theorem cost_lower (hp : 0<p) (hp' : p≤1/2) (ht : 0≤t) (ht' : t≤1)
    (est : Estimate p t i) :
    i * HRat p ≤ IRat p (p*t) := by
  have hn := HRat_nonneg (Rat.le_of_lt hp) (show p≤1 by grind)
  cases est with
  | zero hi =>
    have h₁ := mul_le_right hi hn
    have h₂ := Rat.mul_le_mul_of_nonneg_left ht' (Rat.le_of_lt hp)
    have h₃ := Strip.split_nn (p:=p) (rat_mul_nonneg (Rat.le_of_lt hp) ht) (by grind) (by grind)
    grind
  | @terms a b l u neg k f g w c near hl hl' hk hf hg hr hc hw total =>
    have s : Support u neg c := by
      cases hc with
      | direct h => exact h
      | series n U neg hu hn => exact support8 n U neg hu hn
    have h₁ := first hp hp' ht ht' near hl' hk hf
    have h₂ := mixed hp hp' ht ht' near hk hg
    have h₃ := last hp hp' ht ht' near hl hl' hr s hk hw
    have h₄ := decomposition hp hp' ht ht'
    have h₅ := mul_le_right total hn
    grind

end StepCost

end VariableTree.Analysis
