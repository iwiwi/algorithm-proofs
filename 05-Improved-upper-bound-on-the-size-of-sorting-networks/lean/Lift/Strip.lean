module

public import Lift.Envelope

/-! # Entropy estimates on the density and split strip -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Strip

variable {p d : Rat}

theorem fold_zero {x : Rat} (h : x≤1/2) : light x=x := by
  unfold light; rw [ite_eq_left (by grind)]

theorem fold_mirror (x : Rat) : light (1-x)=light x := by
  unfold light; split <;> split <;> grind

theorem fold_range (hp : 0≤p) (hp' : p≤1) : 0≤light p ∧ light p≤1/2 := by
  unfold light;split <;> grind

theorem fold_children (hd : 0≤d) (hd' : d≤p) (hd'' : d≤1-p) :
    light (p-d)≤2*light p ∧ light (p+d)≤2*light p := by
  unfold light; split <;> split <;> split <;> grind

theorem two_half : 1≤2*ln 2 := by
  have h : ofRat (1/2) ≤ ln 2 := le_trans (ofRat_le_ofRat.mpr (by decide +kernel))
    ln_two_ge_two_thirds
  have : 2*ofRat (1/2)=1 := by
    rw [← embed_two,← embed_mul,← embed_one]
    exact congrArg ofRat (by decide +kernel)
  grind

/-- After reflecting if needed, the single term -p log p suffices. -/
theorem entropy_floor (hp : 0≤p) (hp' : p≤1/2) :
    ofRat p≤2*HRat p := by
  by_cases hz : p=0
  · rw [hz,HRat_zero,embed_zero];grind
  have h₀ : 0<p := by grind
  have h₁ := hRat_nonneg (show 0≤1-p by grind) (by grind)
  have h₂ := ln_mono h₀ hp'
  rw [show (1:Rat)/2= (2:Rat)⁻¹ by decide +kernel,ln_inv (by decide)] at h₂
  have h₃ := mul_le_left h₂ (embed_nn hp)
  have h₄ := mul_le_left two_half (embed_nn hp)
  have he : hRat p = -ofRat p * ln p := by
    rw [hRat,ite_eq_left h₀,scale_eq,ofRat_neg]
  rw [HRat,he]
  grind

private theorem twice_half (x : QReal) : 2*(ofRat (1/2)*x)=x := by
  rw [← times_assoc,← embed_two,← embed_mul, show (2:Rat)*(1/2)=1 by decide +kernel,
    embed_one];grind

theorem split_nn (hd : 0≤d) (hd' : d≤p) (hd'' : d≤1-p) : 0≤IRat p d := by
  by_cases hz : p=0 ∨ p=1
  · have he : d=0 := by grind
    have hz₀ : hRat 0=0 := by unfold hRat;split <;> grind
    have hz₁ : hRat 1=0 := by unfold hRat;rw [ite_eq_left (by decide),ln_one, scale_eq];grind
    rw [he,IRat,JRat,HRat,scale_eq,scale_eq,hz₀,
        show p-0=p by grind,show p+0=p by grind]
    rcases hz with hp|hp
    · rw [hp,hz₀,show (1:Rat)-0=1 by grind,hz₁];grind
    · rw [hp,hz₁,show (1:Rat)-1=0 by grind,hz₀];grind
  have hp : 0<p := by grind
  have hq : 0<1-p := by grind
  have ha := hRat_tangent (show 0≤p-d by grind) (rat_mul_pos hp hp)
  have hb := hRat_tangent hd (rat_mul_pos hp hq)
  have hc := hRat_tangent (show 0≤1-(p+d) by grind) (rat_mul_pos hq hq)
  rw [ln_mul hp hp,scale_eq,embed_mul,ofRat_sub,embed_one] at ha
  rw [ln_mul hp hq,scale_eq,embed_mul,ofRat_sub,embed_one] at hb
  rw [ln_mul hq hq,scale_eq,embed_mul,ofRat_sub,ofRat_sub,ofRat_add,embed_one] at hc
  have hm : JRat p d ≤ 2*HRat p := by
    rw [HRat, hRat, hRat, ite_eq_left hp,ite_eq_left hq, JRat,
      scale_eq,scale_eq,scale_eq,ofRat_neg,ofRat_neg,ofRat_sub,embed_one,embed_two]
    grind
  have hj := twice_half (JRat p d)
  rw [IRat, scale_eq]
  grind

end Strip

end VariableTree.Analysis
