module

public import Lift.Scales

/-! # The normalized complement term and reciprocal coordinates -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Scales

open Strip

variable {x y z : QReal} {p q : Rat}

theorem cancel (e : x*z≤y*z) (hz : 0<z) : x≤y := by
  apply Classical.byContradiction
  intro k
  exact mul_strict (show y<x from k) hz e

theorem cancel_eq (e : x*z=y*z) (hz : 0<z) : x=y :=
  le_antisymm (cancel (by rw [e];exact le_refl _) hz) (cancel (by rw [e];exact le_refl _) hz)

theorem prod_pos (hx : 0<x) (hy : 0<y) : 0<x*y :=
  Lean.Grind.OrderedRing.mul_pos hx hy

theorem Hpos (hp : 0<p) (hp' : p≤1/2) : 0<HRat p := by
  have := entropy_floor (Rat.le_of_lt hp) hp'
  have := embed_pos hp
  grind

theorem Ppos (w : Units) (hp : 0<p) (hp' : p≤1/2) : 0<w.P p := by
  have := w.lower p (Rat.le_of_lt hp) hp'
  have := embed_pos hp
  grind

theorem ell : 0<ln 2 := by
  have := ln_two_ge_two_thirds
  have := embed_pos (by decide +kernel : (0:Rat)<2/3)
  grind

def bar (p : Rat) := if p=0 then (1:QReal) else ofRat p⁻¹*hRat (1-p)

theorem bar_mul (p : Rat) : ofRat p*bar p = hRat (1-p) := by
  by_cases h : p=0
  · rw [h,embed_zero,show (1:Rat)-0=1 by grind,hRat_one];grind
  rw [bar,ite_eq_right h,← times_assoc,← embed_mul,Rat.mul_inv_cancel _ h,embed_one]
  grind

theorem H_eq (hp : 0<p) : HRat p = ofRat p*(bar p-ln p) := by
  have h : hRat p = -ofRat p*ln p := by rw [hRat,ite_eq_left hp,scale_eq,ofRat_neg]
  rw [HRat,h,← bar_mul];grind

theorem bar_nn (hp : 0≤p) (hq : p≤1) : 0≤bar p := by
  have := hRat_nonneg (show 0≤1-p by grind) (by grind)
  unfold bar
  split
  · grind
  exact mul_nn (embed_nn (Rat.le_of_lt (rat_inv_pos (by grind)))) this

theorem bar_mono (hp : 0≤p) (h : p≤q) (hq : q≤1/2) : bar q≤bar p := by
  by_cases hz : q=0
  · rw [show p=q by grind];exact le_refl _
  have hq' : 0<q := by grind
  apply cancel _ (embed_pos hq')
  rw [times_comm (bar q),bar_mul]
  by_cases h₀ : p=0
  · have h₁ := hRat_tangent (show 0≤1-q by grind) (show (0:Rat)<1 by decide)
    rw [ln_one,scale_eq,embed_one,ofRat_sub,embed_one] at h₁
    rw [h₀,bar,ite_eq_left rfl];grind
  have hp' : 0<p := by grind
  apply cancel _ (embed_pos hp')
  have hc : 0<1-p := by grind
  have h₁ := hRat_tangent (show 0≤1-q by grind) hc
  have h₂ := hRat_tangent (show (0:Rat)≤1 by decide) hc
  have h₃ := bar_mul p
  rw [hRat,ite_eq_left hc,scale_eq,ofRat_neg] at h₃
  have h₄ := mul_le_right h₁ (embed_nn hp)
  have h₅ := mul_le_right h₂ (embed_nn (show 0≤q-p by grind))
  simp only [scale_eq,hRat_one,ofRat_sub,embed_one] at h₃ h₄ h₅
  have := congrArg (fun x => ofRat q*x) h₃
  grind

/-- y is the reciprocal chart, k the ratio p/H(p). -/
structure Coordinate (p : Rat) (y k : QReal) : Prop where
  yp : 0<y
  kp : 0<k
  first : y*(-ln p) = ln 2
  second : k*HRat p = ofRat p

theorem coordinate (hp : 0<p) (hp' : p≤1/2) : ∃ y k, Coordinate p y k := by
  have h₀ := Sweep.density hp hp'
  have h₁ := ln_two_ge_two_thirds
  obtain ⟨t,ht,ht'⟩ := Sweep.reciprocal (by decide +kernel : (0:Rat)<1/3) (-ln p)
    (by rw [show (2:Rat)*(1/3)=2/3 by decide +kernel];exact le_trans h₁ h₀)
  obtain ⟨s,hs,hs'⟩ := Sweep.entropy_inverse hp hp'
  have ht₀ : 0<t := by
    by_cases h : t=0
    · rw [h] at ht;grind
    grind
  have hs₀ : 0<s := by
    by_cases h : s=0
    · rw [h] at hs;grind
    grind
  exact ⟨ln 2*t,ofRat p*s,prod_pos ell ht₀,prod_pos (embed_pos hp) hs₀,
    by rw [times_assoc,ht];grind,by rw [times_assoc,hs];grind⟩

theorem Coordinate.entropy {y k : QReal} (e : Coordinate p y k) (hp : 0<p) :
    k*(bar p-ln p)=1 := by
  have h := e.second
  rw [H_eq hp] at h
  exact cancel_eq (by grind) (embed_pos hp)

end Scales

end VariableTree.Analysis
