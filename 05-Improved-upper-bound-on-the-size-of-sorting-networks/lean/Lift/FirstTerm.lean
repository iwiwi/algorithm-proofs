module

public import Lift.RayCost

/-! # The additional lower bound at small densities -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace StepCost

variable {p t a b l u : Rat} {neg : Bool} {f k : QReal}

/-- This condition describes the alternative calculation of the first
term. y is the reciprocal of -log₂ p and Z is an upper bound on y H/p.
The last field only uses the lower p endpoint l in the linear term. -/
structure Alternative (p b l : Rat) (y Z f : QReal) : Prop where
  positive : 0<y
  coordinate : y * (-ln p) = ln 2
  denominator : y * HRat p ≤ ofRat p*Z
  sign : 0≤f
  numerator : f * Z ≤ ofRat (1-b)*ln 2 +
    y * (-hRat (1-b) - ofRat (1-b) + ofRat l)

theorem Alternative.safe {y Z : QReal} (h : Alternative p b l y Z f)
    (hp : 0<p) (hl : l≤p) :
    f*HRat p ≤ ofRat p*rel (1-b) p := by
  have hey := h.coordinate
  have hn := h.numerator
  rw [← hey] at hn
  have hu := mul_le_left (ofRat_le_ofRat.mpr hl) (show 0≤y by
    have := h.positive;grind)
  have hv : f*Z ≤ y * rel (1-b) p := by unfold rel;grind
  have hd := mul_le_left h.denominator h.sign
  have hw := mul_le_left hv (embed_nn (Rat.le_of_lt hp))
  apply Classical.byContradiction
  intro hn'
  have hs := mul_strict (show ofRat p*rel (1-b) p < f*HRat p from hn') h.positive
  apply hs
  grind

private theorem scale_lower {x y : QReal}
    (hp : 0<p) (hp' : p≤1/2) (hk : k*HRat p≤ofRat p)
    (hx : 0≤x) (hy : y≤k*x) :
    y*HRat p≤ofRat p*x := by
  have ha := mul_le_right hy (HRat_nonneg (Rat.le_of_lt hp) (by grind))
  have hb := mul_le_right hk hx
  grind

theorem first (hp : 0<p) (hp' : p≤1/2) (ht : 0≤t) (ht' : t≤1)
    (near : Near p t a b neg) (hl : l≤p)
    (hk : k*HRat p ≤ ofRat p)
    (hf : f ≤ k*rel (1-b) a ∨ ∃ y Z, Alternative p b l y Z f) :
    f*HRat p ≤ ofRat p*rel (1-t) p := by
  have h := endpoints hp hp' ht ht' near
  rcases hf with h₁|⟨y,Z,h₂⟩
  · have hx := rel_nn (show 0≤1-b by have := near.2.2.2.1;grind) near.1
    exact le_trans (scale_lower hp hp' hk hx h₁) (mul_le_left h.1 (embed_nn (Rat.le_of_lt hp)))
  · exact le_trans (h₂.safe hp hl) (mul_le_left h.2.2 (embed_nn (Rat.le_of_lt hp)))

theorem mixed (hp : 0<p) (hp' : p≤1/2) (ht : 0≤t) (ht' : t≤1)
    (near : Near p t a b neg) (hk : k*HRat p ≤ ofRat p)
    (hf : f ≤ k*rel b (1-a)) :
    f*HRat p ≤ ofRat p*rel t (1-p) := by
  have h := endpoints hp hp' ht ht' near
  have hx := rel_nn near.2.2.1 (show 0<1-a by have := near.2.1;grind)
  exact le_trans (scale_lower hp hp' hk hx hf) (mul_le_left h.2.1 (embed_nn (Rat.le_of_lt hp)))

theorem last {c : QReal} (hp : 0<p) (hp' : p≤1/2) (ht : 0≤t) (ht' : t≤1)
    (near : Near p t a b neg) (hl : 0≤l) (hl' : l≤p)
    (hr : u*((1-l)*(1-l)) ≤ delta a b neg*l) (s : Support u neg c)
    (hk : k*HRat p ≤ ofRat p)
    (hf : f ≤ k*(ofRat (delta a b neg)*c)) :
    f*HRat p ≤ ofRat ((1-p)*(1-p))*SmallRatio.divergence (argument p t) := by
  have hx := mul_nn (embed_nn (delta_le near).1) s.nn
  have h := third hp hp' ht ht' near hl hl' hr s
  rw [times_assoc] at h
  exact le_trans (scale_lower hp hp' hk hx hf) h

end StepCost

end VariableTree.Analysis
