module

public import Lift.LogCut

/-! # Existence of the fractional powers in the price scales -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Scales

open Strip

def slope : Rat := 3518437208883/4398046511104

def alpha := ofRat slope

theorem alpha_bounds : 0≤alpha ∧ alpha≤1 ∧ 3≤4*alpha := by
  have h₀ := embed_nn (show 0≤slope by decide +kernel)
  have h₁ := ofRat_le_ofRat.mpr (show slope≤1 by decide +kernel)
  have h₂ := ofRat_le_ofRat.mpr (show 3≤4*slope by decide +kernel)
  rw [embed_one] at h₁
  rw [embed_mul] at h₂
  exact ⟨h₀,h₁,h₂⟩

def X (p : Rat) := p*(1-p)

theorem Xpos {p : Rat} (hp : 0<p) (hp' : p≤1/2) : 0<X p :=
  rat_mul_pos hp (by grind)

private theorem Xbounds {p : Rat} (hp : 0<p) (hp' : p≤1/2) :
    ofRat p ≤ 2*ofRat (X p) ∧ X p≤p := by
  have ha := Rat.mul_le_mul_of_nonneg_left (show 1≤2*(1-p) by grind) (Rat.le_of_lt hp)
  have hb := rat_mul_nonneg (Rat.le_of_lt hp) (Rat.le_of_lt hp)
  rw [← embed_two,← embed_mul]
  exact ⟨ofRat_le_ofRat.mpr (by unfold X;grind),by unfold X;grind⟩

private theorem exponent {p : Rat} (hp : 0<p) (hp' : p≤1/2) :
    ln (X p) ≤ alpha*ln (X p) ∧ alpha*ln (X p) ≤ 0 ∧
    4*(alpha*ln (X p))≤3*ln p := by
  obtain ⟨ha,hb,hc⟩ := alpha_bounds
  have h₀ := ln_mono (Xpos hp hp') (Xbounds hp hp').2
  have h₁ := ln_mono hp (show p≤1 by grind)
  rw [ln_one] at h₁
  have hn : 0≤ -ln (X p) := by grind
  have := mul_le_right hb hn
  have := mul_nn ha hn
  have := mul_le_right hc hn
  grind

/-- The formal analogue of the functions P=X^α and D=P/H. -/
structure Genuine (w : Units) : Prop where
  at_zero : w.P 0=0 ∧ w.D 0=0
  log : ∀ p, 0<p → p≤1/2 → LogOf (w.P p) (alpha*ln (X p))

private structure Point (p : Rat) (y : QReal × QReal) : Prop where
  lower : ofRat p≤2*y.1
  fourth : y.1^4 ≤ (ofRat p)^3
  nn : 0≤y.2
  scale : y.2*HRat p=y.1
  at_zero : p=0 → y.1=0 ∧ y.2=0
  log : 0<p → LogOf y.1 (alpha*ln (X p))

private theorem point (p : Rat) : ∃ y, 0≤p → p≤1/2 → Point p y := by
  by_cases h : 0<p ∧ p≤1/2
  · obtain ⟨hp,hp'⟩ := h
    obtain ⟨hl,hu,hr⟩ := exponent hp hp'
    obtain ⟨x,hx⟩ := realize (Xpos hp hp') (by decide : (0:Rat)<1) hl (by rwa [ln_one])
    obtain ⟨y,hy,hy'⟩ := Sweep.entropy_inverse hp hp'
    have h₀ := (rational_log (Xpos hp hp')).mono hx hl
    have h₁ := (Xbounds hp hp').1
    have h₂ := embed_nn (Rat.le_of_lt hp)
    have h₃ := mul_nn (show 0≤x by grind) hy'
    have h₄ := rational_log hp
    have h₅ := ((hx.mul hx).mul (hx.mul hx)).mono ((h₄.mul h₄).mul h₄) (by grind)
    refine ⟨(x,x*y),fun _ _ => ⟨?_,?_,h₃,?_,fun e => by grind,fun _ => hx⟩⟩
    · change ofRat p≤2*x;grind
    · change x^4 ≤ (ofRat p)^3;grind
    · change x*y*HRat p=x;rw [times_assoc,hy];grind
  refine ⟨(0,0),fun hp hp' => ?_⟩
  have e : p=0 := by grind
  rw [e]
  exact ⟨by simp only [embed_zero];grind,by simp only [embed_zero];grind,le_refl _,
    by change 0*HRat 0=(0:QReal);grind,fun _ => ⟨rfl,rfl⟩,by intro k;grind⟩

theorem exist : ∃ w, Genuine w := by
  let Y := fun p => Classical.choose (point p)
  have h (p : Rat) (h₀ : 0≤p) (h₁ : p≤1/2) : Point p (Y p) :=
    Classical.choose_spec (point p) h₀ h₁
  let w : Units := ⟨fun p => (Y p).1,fun p => (Y p).2,fun p l r => (h p l r).lower,
    fun p l r => (h p l r).fourth,fun p l r => (h p l r).nn,fun p l r => (h p l r).scale⟩
  exact ⟨w,(h 0 (by decide) (by decide +kernel)).at_zero rfl,
    fun p l r => (h p (Rat.le_of_lt l) r).log l⟩

end Scales

end VariableTree.Analysis
