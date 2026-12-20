module

public import Lift.Curvature

/-! # The logarithmic cost of the common tilt -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

variable {K s Z l : Nat} {v w R u : Rat}

theorem logU (hu : 0≤u) (hr : 1≤R) :
    ln (linear u R) ≤ ofRat (u*(R-1)-u^2*((R-1)^2/(2*linear u R))) := by
  have h := linear_big hu hr
  have eq : linear u R-1=u*(R-1) := by unfold linear; grind
  have hl := log_high h
  rw [eq] at hl
  have hh : (u*(R-1))^2/(2*linear u R) = u^2*((R-1)^2/(2*linear u R)) := by
    rw [Rat.div_def,Rat.div_def]; grind
  rw [hh] at hl; exact hl

theorem logV (hu : 0≤u) (hu' : u≤1) (hx : 0<R) (hr : R≤1) :
    ln (linear u R) ≤ ofRat (u*(R-1)-u^2*((1-R)^2/2)) := by
  have h := linear_pos hu hu' hx
  have hb : linear u R ≤ 1 := by
    have := rat_mul_nonneg hu (show 0≤1-R by grind); unfold linear; grind
  have he : linear u R - 1 - (1-linear u R)^2/2 = u*(R-1)-u^2*((1-R)^2/2) := by
    unfold linear; grind
  rw [← he]; exact log_low h hb

theorem mix_cap (h : Z ≤ K) (hu : 0≤u) (hu' : u≤1) (hv : 0<v) (hv' : v≤1/2)
    (eq : R = chosen K Z v) :
    ofRat (K-Z:Nat) * ln (linear u R) + ofRat Z * ln (linear u (R*v))
      ≤ ofRat ((Z:Rat)*(1-zed K Z)/128) := by
  subst R
  obtain ⟨ha,hb,hc,hd,he,_⟩ := chosen_bounds h hv hv'
  have hr := chosen_ge h hv hv'
  let x := chosen K Z v
  have hx : 0 < x*v := rat_mul_pos (by grind) hv
  have h₁ := mul_le_left (logU hu hr) (embed_nn (rat_natCast_nonneg (K-Z)))
  have h₂ := mul_le_left (logV hu hu' hx (by grind)) (embed_nn (rat_natCast_nonneg Z))
  apply le_trans (add_le_add h₁ h₂)
  rw [← embed_mul,← embed_mul,← ofRat_add,ofRat_le_ofRat,cast_diff h]
  let z := zed K Z
  have hz : Ratio Z (2*K-Z) z := ratio (by omega)
  have hnn := rat_mul_nonneg (rat_natCast_nonneg Z) (show 0≤1-z by have := hz.le;grind)
  have hf := rat_mul_nonneg hnn (square_nn (1-4*u))
  have hg := linear_part h he
  have hq := rat_mul_le_mul_of_nonneg_right (quadratic_part h hu hu' hr ha hb hc hd) (square_nn u)
  have ht : ((K:Rat)-Z) * (u*(x-1)-u^2*((x-1)^2/(2*linear u x))) +
        Z*(u*(x*v-1)-u^2*((1-x*v)^2/2)) =
      ((Z:Rat)*(1-z)/16)*u -
      (((K:Rat)-Z)*((x-1)^2/(2*linear u x))+Z*((1-x*v)^2/2))*u^2 := by
    rw [← hg]
    grind
  rw [ht]
  grind

theorem relief_bound (h : Z ≤ K) (hw : 0<w) (hw' : w ≤ 1) :
    0 < relief (fraction Z K) w ∧
    ln (relief (fraction Z K) w) ≤ -ofRat (shape (zed K Z)*(1-w)) := by
  have ht := rat_mul_nonneg (show 0≤1-w by grind) (square_nn (1-fraction Z K))
  have hc : 0 < relief (fraction Z K) w := by unfold relief;grind
  refine ⟨hc,?_⟩
  rw [shape_eq h, ← ofRat_neg]
  apply le_trans (ln_le_sub_one hc)
  rw [ofRat_le_ofRat]; unfold relief;grind

theorem chosen_log (h : Z ≤ K) (hv : 0<v) (hv' : v ≤ 1/2) (eq : R = chosen K Z v) :
    ln (bend (zed K Z)) + ofRat (zed K Z*(1-2*v)) ≤ ln R := by
  subst R
  obtain ⟨_,_,_,_,he,hl⟩ := chosen_bounds h hv hv'
  have hr := chosen_ge h hv hv'
  have hh := ln_le_sub_one hl
  rw [show 1-zed K Z*(1-2*v)-1 = -(zed K Z*(1-2*v)) by grind,ofRat_neg] at hh
  rw [← he,ln_mul (by grind) hl]
  grind


noncomputable def debit (z : Rat) (s : Nat) (a b : Rat) : QReal :=
  ofRat s * ln (bend z) + ofRat (z*a+shape z*b)

theorem tilt_debit (h : Z ≤ K) (hs : s ≤ K) (hv : 0<v) (hv' : v ≤ 1/2)
    (hw : 0<w) (hw' : w≤1) (eq : R = chosen K Z v) :
    0 < dual K s Z l v w R ∧
      ln (dual K s Z l v w R) +
      debit (zed K Z) s (s*(1-2*v)) (l*(1-w)) ≤ ofRat ((Z:Rat)*(1-zed K Z)/128) := by
  let u := fraction s K
  have hu : Ratio s K u := ratio hs
  have hr : 0<R := by have := chosen_ge h hv hv'; grind
  have hu₀ := linear_pos hu.nn hu.le hr
  have hv₀ := linear_pos hu.nn hu.le (rat_mul_pos hr hv)
  have hi := Rat.inv_pos.mpr hr
  obtain ⟨hr₀,hr₁⟩ := relief_bound h hw hw'
  have h₁ := rat_pow_pos hu₀ (K-Z)
  have h₂ := rat_pow_pos hv₀ Z
  have h₃ := rat_pow_pos hi s
  have h₄ := rat_pow_pos hr₀ l
  have h₁₂ := rat_mul_pos h₁ h₂
  have h₁₃ := rat_mul_pos h₁₂ h₃
  refine ⟨rat_mul_pos h₁₃ h₄,?_⟩
  simp only [dual]
  rw [ln_mul h₁₃ h₄,ln_mul h₁₂ h₃, ln_mul h₁ h₂,ln_pow hu₀,ln_pow hv₀,
    ln_pow hi,ln_pow hr₀,ln_inv hr]
  simp only [scale_eq,debit]
  have ht := mul_le_left (chosen_log h hv hv' eq) (embed_nn (rat_natCast_nonneg s))
  have hl := mul_le_left hr₁ (embed_nn (rat_natCast_nonneg l))
  have hm := mix_cap h hu.nn hu.le hv hv' eq
  have hh : ofRat (zed K Z*(s*(1-2*v))+shape (zed K Z)*(l*(1-w))) =
      ofRat s*ofRat (zed K Z*(1-2*v)) + ofRat l*ofRat (shape (zed K Z)*(1-w)) := by
    rw [← embed_mul, ← embed_mul, ← ofRat_add]
    congr 1; grind
  rw [hh]
  grind

end VariableTree.Analysis
