module

public import Lift.Complement

/-! # Certifying the minimum of the child entropy estimate at an endpoint -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Scales

/-- Lower support at an endpoint t. The same bound on the bracket
must hold at both endpoints of the interval for k=p/H(p). -/
structure End (f b t : Rat) (D k₀ k₁ : QReal) where
  r : Rat
  positive : 0<r
  scale : ln f ≤ alpha*ln b + (1-alpha)*ln t + ln r
  first : ofRat r ≤ 1+k₀*(D-ln t)
  last : ofRat r ≤ 1+k₁*(D-ln t)

variable {f b l h t v r : Rat} {D k₀ k₁ k x y : QReal}

theorem interval (hl : k₀≤k) (hh : k≤k₁) (u w z : QReal)
    (hu : z≤u+k₀*w) (hv : z≤u+k₁*w) : z≤u+k*w := by
  rcases total 0 w with hn|hn
  · have := mul_le_right hl hn;grind
  · have := mul_le_right hh (show 0≤ -w by grind);grind

private theorem tangent (hr : 0<r) (ht : 0<t) :
    ofRat r*(ln t-ln r) ≤ ofRat t-ofRat r := by
  have hx := ln_le_sub_one (rat_div_pos ht hr)
  rw [ln_div ht hr,ofRat_sub,embed_one] at hx
  have h₁ := mul_le_right hx (embed_nn (Rat.le_of_lt hr))
  have h₂ : ofRat (t/r)*ofRat r=ofRat t := by
    rw [← embed_mul,rat_div_mul_cancel (Rat.ne_of_gt hr)]
  grind

private theorem End.line (a : End f b t D k₀ k₁) (hl : k₀≤k) (hh : k≤k₁)
    (hr : 0<r) (hz : ln r + alpha*ln b + (1-alpha)*ln v ≤ ln f) :
    ofRat r+(1-alpha)*ofRat r*(ln v-ln t) ≤ 1+k*(D-ln t) := by
  have h₁ := interval hl hh 1 _ _ a.first a.last
  have h₂ := tangent hr a.positive
  have h₃ := mul_le_left (le_trans hz a.scale) (embed_nn (Rat.le_of_lt hr))
  grind

/-- In log coordinates the desired inequality compares an exponential
with a line. Take the tangent at the candidate rational r. One of
the endpoint comparisons suffices, depending on the slope. -/
theorem two_ends (e₀ : End f b l D k₀ k₁) (e₁ : End f b h D k₀ k₁)
    (hl : k₀≤k) (hh : k≤k₁) (hp : 0<l) (ha : l≤v) (hb : v≤h)
    (hr : 0<r) (hz : ln r + alpha*ln b + (1-alpha)*ln v ≤ ln f) :
    ofRat r ≤ 1+k*(D-ln v) := by
  rcases total k ((1-alpha)*ofRat r) with hk|hk
  · have h₁ := e₀.line hl hh hr hz
    have h₂ := mul_le_right hk (show 0≤ln v-ln l by have := ln_mono hp ha;grind)
    grind
  · have h₁ := e₁.line hl hh hr hz
    have h₂ := mul_le_right hk (show 0≤ln h-ln v by
      have := ln_mono (by grind : 0<v) hb
      grind)
    grind

theorem dense_le (hy : 0<y) (hk : 0<k)
    (h : ∀ r : Rat, 0<r → ofRat r*y<x → ofRat r≤k) : x≤k*y := by
  obtain ⟨u,hu,hu'⟩ := between hy
  obtain ⟨w,hw,_⟩ := Sweep.reciprocal (rat_div_pos (positive_rat hu) (by decide : (0:Rat)<2))
    y (by
      rw [show 2*(u/2)=u by have := rat_div_mul_cancel (a:=u) (by decide : (2:Rat)≠0);grind]
      grind)
  apply Classical.byContradiction
  intro g
  have hr : k<x*w := by
    intro h'
    have := mul_le_right h' (show 0≤y by grind)
    rw [times_assoc,hw] at this
    exact g (by grind)
  obtain ⟨r,hr,hr'⟩ := between hr
  have h₁ := mul_strict hr' hy
  rw [times_assoc x,hw] at h₁
  exact hr (h r (positive_rat (by grind)) (by grind))

end Scales

end VariableTree.Analysis
