module

public import Lift.Taylor

/-! # A logarithmic specification for the exponential approximations -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Series

variable {x y k a b : Rat}

private theorem over (ha : 0<a) (hb : 0<b) (hk : 0≤k) (hr : k≤3/4)
    (h : b-a≤k*b) : ln b-ln a ≤ ofRat k+ofRat (4*k^2) := by
  rw [← ofRat_add]
  apply le_trans (logstep ha hb).2
  apply ofRat_le_ofRat.mpr
  rw [rat_div_le_iff ha]
  apply Rat.le_of_mul_le_mul_left _ (show 0<1-k by grind)
  have h₁ := rat_mul_nonneg (rat_pow_nonneg hk 2) (show 0≤3-4*k by grind)
  have h₂ := rat_mul_nonneg h₁ (Rat.le_of_lt ha)
  grind

private theorem under (ha : 0<a) (hb : 0<b) (hk : 0≤k)
    (h : k*a≤b-a) : ofRat k ≤ ln b-ln a +ofRat (k^2) := by
  have hl : k-k^2≤(b-a)/b := by
    rw [rat_le_div_iff hb]
    apply Rat.le_of_mul_le_mul_left _ (show 0<1+k by grind)
    have := rat_mul_nonneg (rat_pow_nonneg hk 3) (Rat.le_of_lt hb)
    grind
  have h₁ := le_trans (ofRat_le_ofRat.mpr hl) (logstep ha hb).1
  rw [ofRat_sub] at h₁
  grind

theorem exponential (hx : 0≤x) (hr : x≤3/4) (n : Nat) :
    ln (series (n+1) x)≤ofRat x ∧ ofRat x≤ln (envelope (n+1) x) := by
  constructor
  · have h := mesh (fun a => ln (series (n+1) a)-ofRat a) hx (by decide : (0:Rat)≤4)
    rw [series_zero,ln_one,embed_zero] at h
    suffices ln (series (n+1) x)-ofRat x ≤0-0 by grind
    apply h
    intro a b ha hb hc
    have hp := Rat.le_trans ha hb
    have ht := (series_step ha hb n).2
    have hq := rat_mul_nonneg (addend_nn hp (n+1)) (show 0≤b-a by grind)
    have hw : series (n+1) b - series (n+1) a ≤ (b-a)*series (n+1) b := by
      rw [series_eq n b] at ht ⊢;grind
    have hh := over (series_pos ha (n+1)) (series_pos hp (n+1)) (show 0≤b-a by grind) (by grind) hw
    rw [ofRat_sub] at hh
    grind
  · have h := mesh (fun a => ofRat a-ln (envelope (n+1) a)) hx (by decide : (0:Rat)≤1)
    rw [envelope_zero,ln_one,embed_zero] at h
    suffices ofRat x-ln (envelope (n+1) x) ≤ 0-0 by grind
    apply h
    intro a b ha hb hc
    have hp := Rat.le_trans ha hb
    have hw := envelope_step ha hb (by grind) n
    have hh := under (envelope_pos ha (n+1)) (envelope_pos hp (n+1)) (show 0≤b-a by grind)
      (by grind)
    rw [ofRat_sub] at hh
    rw [Rat.one_mul]
    grind

private theorem truncated {δ : Rat} (hx : 0≤x) (hr : x≤3/4) (n : Nat)
    (error : 2/fac (n+2) ≤ δ) :
    ln (series (n+1) x)≤ofRat x ∧ ofRat x≤ln (series (n+1) x+δ) := by
  have h₀ := rat_pow_le_pow hx (show x≤1 by grind) (n+2)
  have h₁ : (1:Rat)^(n+2)=1 := by
    generalize n+2=m
    induction m with
    | zero => exact Rat.pow_zero _
    | succ _ h => rw [Rat.pow_succ,h,Rat.mul_one]
  have h₂ : 2*addend (n+2) x ≤ 2/fac (n+2) := by
    have h₃ := rat_div_mul_cancel (a:=x^(n+2)) (Rat.ne_of_gt (fac_pos (n+2)))
    rw [addend,rat_le_div_iff (fac_pos _)]
    grind
  have h₄ := exponential hx hr n
  exact ⟨h₄.1,le_trans h₄.2 (ln_mono (envelope_pos hx (n+1)) (by unfold envelope;grind))⟩

theorem exp42 (hx : 0≤x) (hr : x≤3/4) :
    ln (series 16 x)≤ofRat x ∧ ofRat x≤ln (series 16 x+1/4398046511104) :=
  truncated hx hr 15 (by decide +kernel)

theorem exp55 (hx : 0≤x) (hr : x≤3/4) :
    ln (series 20 x)≤ofRat x ∧ ofRat x≤ln (series 20 x+1/36028797018963968) :=
  truncated hx hr 19 (by decide +kernel)

end Series

end VariableTree.Analysis
