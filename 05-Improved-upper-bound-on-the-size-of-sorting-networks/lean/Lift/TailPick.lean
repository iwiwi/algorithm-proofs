module

public import Lift.SmallChild

/-! # A finite test for eliminating three prices -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep Strip StepCost

variable {t r i : Bool} {s : Box} {p d W B C : Rat} {b : Band}
    {A : Data} {h : History} {w y k : QReal} {g : Frame t s}

/-- For the tail option it suffices to specify two rows with the same
surcharge and average the base price. z bounds the child's ratio. -/
structure Fee (A : Data) (h : History) (r i : Bool) (b : Band) (g : Frame t s)
    (W B C : Rat) where
  a : Key
  d : Key
  u : Rat
  v : Rat
  f : Rat
  z : Rat
  lo : Line A h (fold i r) b a u
  hi : Line A h (fold i r) b d v
  lf : 0≤f
  hf : f≤1
  zn : 0≤z
  cap : g.yh<1
  scale : ofRat g.yh ≤ ofRat z*((1-ofRat g.yh)*ln 2)
  same : surcharge d A=surcharge a A
  mean : B=blendQ f (a.base A) (d.base A)
  cost : ofRat W*(ofRat (blendQ f u v)+ofRat z*surcharge a A) ≤ ofRat C

private theorem position {a d u v f X : QReal}
    (hl : a≤u) (hh : d≤v) (l : 0≤u) (h : 0≤v) (lo : 0≤f) (hi : f≤1)
    (hw : 0≤w) (hw' : w≤X) {price fee : QReal} (hn : 0≤fee) (hp : price≤fee) :
    w*(f*a+(1-f)*d+price) ≤ X*(f*u+(1-f)*v+fee) := by
  have h₀ := mul_le_left hl lo
  have h₁ := mul_le_left hh (show 0≤1-f by grind)
  have h₂ := mul_nn lo l
  have h₃ := mul_nn (show 0≤1-f by grind) h
  have h₄ := mul_le_left (show f*a+(1-f)*d+price ≤ f*u+(1-f)*v+fee by grind) hw
  exact le_trans h₄ (mul_le_right hw' (by grind))

theorem Fee.read (a : Fee A h r i b g W B C)
    (e : InBox t r s p d) (c : Coordinate p y k)
    (hp : 0<light (child i p d))
    (hb : b.contains ((A.pick (light (child i p d))).val A.knot))
    (hn : 0≤w) (hw : w≤ofRat W) :
    ∃ Y y' k', Mixture A.sheet.family h (child i p d) Y ∧ Y.b=ofRat B ∧
      Coordinate (light (child i p d)) y' k' ∧ w*(Y.a+k'*premium Y) ≤ ofRat C := by
  have hq := (minority e i).2
  obtain ⟨y',k',c'⟩ := coordinate hp hq
  have hk := small e c hp (child_cap e i) hq c' a.cap a.scale
  let L := a.a.plane A h (fold i r) (child i p d)
  let R := a.d.plane A h (fold i r) (child i p d)
  let Y := L.blend R (ofRat a.f)
  have hl := embed_nn a.lf
  have hu := ofRat_le_ofRat.mpr a.hf
  rw [embed_one] at hu
  have hc : premium Y = surcharge a.a A := by
    unfold Y L R; rw [charge_blend,Key.charge,Key.charge,a.same];grind
  refine ⟨Y,y',k',.mix hl hu (.one (a.a.facing A h e hp)) (.one (a.d.facing A h e hp)),?_,c',?_⟩
  · rw [a.mean,embed_blend]
    change ofRat a.f*L.b+(1-ofRat a.f)*R.b=_
    unfold L R;rw [(a.a.price A _ _ _).1,(a.d.price A _ _ _).1]
  · have h₀ := mul_le_right hk (surcharge_nn a.a A)
    have h₁ := mul_nn (embed_nn a.zn) (surcharge_nn a.a A)
    have h₂ := position (a.lo.read hb) (a.hi.read hb) (embed_nn a.lo.nonnegative)
      (embed_nn a.hi.nonnegative) hl hu hn hw h₁ h₀
    have h₃ := a.cost
    rw [embed_blend] at h₃
    rw [hc]
    exact le_trans h₂ h₃

end Boxes

end VariableTree.Analysis
