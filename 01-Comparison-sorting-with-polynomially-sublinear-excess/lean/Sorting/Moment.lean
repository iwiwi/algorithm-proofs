module

public import Sorting.Separation

@[expose] public section

/-!
# Charging short intervals to the separation estimate
-/

namespace Sorting
noncomputable section

theorem rpow_gap {x θ : ℝ} (hx : 0 < x) : x ^ θ - 1 ≤ x ^ θ * (θ * Real.log x) := by
  have hp := Real.rpow_pos_of_pos hx θ
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv,Real.log_rpow hx] at h
  have hh := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub,mul_inv_cancel₀ hp.ne'] at hh
  linarith only [hh]

theorem rpow_gap_le {x θ : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ θ) (hθ : θ ≤ 1) :
    x ^ θ - 1 ≤ x^2 * θ := by
  have hp := zero_lt_one.trans_le hx
  apply (rpow_gap hp).trans
  have h := mul_le_mul (Real.rpow_le_self_of_one_le hx hθ)
    (mul_le_mul_of_nonneg_left (show Real.log x ≤ x by linarith [Real.log_le_sub_one_of_pos hp]) ht)
    (mul_nonneg ht (Real.log_nonneg hx)) hp.le
  linarith only [h]

theorem absorb_growth {R a δ : ℝ} (hR : 1 ≤ R) (hR' : R ≤ 2) (ha : 0 ≤ a)
    (hd : 0 ≤ δ) (h : a - 1 ≤ δ * (R-a)) (d : ℕ) :
    a^(d+1) - 1 ≤ δ * R^d := by
  induction d with
  | zero =>
    rw [pow_one,pow_zero,mul_one]
    by_cases hv : a ≤ 1
    · linarith
    · have h' := mul_le_mul_of_nonneg_left (show R-a ≤ 1 by linarith) hd
      linarith
  | succ d ih =>
    have h' := mul_le_mul_of_nonneg_right ih ha
    have h'' := mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans hR) d)
    rcases le_total a 1 with hl|hl
    · exact (sub_nonpos.mpr (pow_le_one₀ ha hl)).trans
        (mul_nonneg hd (pow_nonneg (zero_le_one.trans hR) _))
    have he := le_mul_of_one_le_right (sub_nonneg.mpr hl) (one_le_pow₀ hR (n := d))
    rw [pow_succ a,pow_succ R]
    linarith only [h',h'',he]

namespace Box

/-- Constants are deliberately loose. The penalty has the same base as
the penalty in the separation lemma. -/
theorem moment {θ x : ℝ} (hp : 0 < x) (ht : 0 ≤ θ) (ht' : θ ≤ 1/2^44)
    (d : ℕ) (hx : x ≤ 16384 * (25:ℝ)^d) :
    x^θ - 1 ≤ (2:ℝ)^44 * θ * ratio^d := by
  let a := (16384:ℝ)^θ
  have ha : 0 < a := by unfold a; positivity
  have hh : a - 1 ≤ (16384:ℝ)^2 * θ :=
    rpow_gap_le (by norm_num) ht (by linarith)
  have hc : 1/2^16 ≤ ratio - a := by unfold ratio;linarith only [hh,ht']
  have h : a - 1 ≤ (2:ℝ)^44*θ * (ratio-a) := by
    linarith only [hh,mul_le_mul_of_nonneg_left hc ht]
  have he : x^θ ≤ a^(d+1) := by
    have hb : x ≤ (16384:ℝ)^(d+1) := by
      rw [pow_succ']
      exact hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
        (by norm_num))
    have hr := Real.rpow_le_rpow hp.le hb ht
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm ((↑(d+1)):ℝ),
      Real.rpow_mul_natCast (by norm_num)] at hr
    exact hr
  apply (sub_le_sub he le_rfl).trans
  exact absorb_growth ratio_gt.le (by unfold ratio;norm_num) ha.le (by positivity) h d

theorem Separated.length {A B : Box} {q L : ℝ} {k d n : ℕ} (h : A.Separated B q k d n)
    (hx : L ≤ 16384*A.wx) (hy : L ≤ 16384*A.wy) :
    L / B.wx ≤ 16384 * (25:ℝ)^d ∧ L / B.wy ≤ 16384 * (25:ℝ)^d := by
  rw [div_le_iff₀ B.wxp, div_le_iff₀ B.wyp]
  constructor
  · linarith only [hx,h.keep.left]
  · linarith only [hy,h.keep.right]

theorem Separated.charge {A B : Box} {q L β θ : ℝ} {k d n : ℕ} (h : A.Separated B q k d n)
    (hL : 0 < L) (hβ : 0 ≤ β) (ht : 0 ≤ θ) (ht' : θ ≤ 1/2^44)
    (hq : (2:ℝ)^45 * β * θ ≤ q)
    (hx : L ≤ 16384*A.wx) (hy : L ≤ 16384*A.wy) :
    (n:ℝ) + lg B.wx + β*(L/B.wx)^θ + lg B.wy + β*(L/B.wy)^θ ≤
      lg A.area + 2*β + 12*q := by
  obtain ⟨hl,hr⟩ := h.length hx hy
  have h₁ := mul_le_mul_of_nonneg_left (moment (div_pos hL B.wxp) ht ht' d hl) hβ
  have h₂ := mul_le_mul_of_nonneg_left (moment (div_pos hL B.wyp) ht ht' d hr) hβ
  have h₃ := mul_le_mul_of_nonneg_right hq (pow_nonneg ratio_pos.le d)
  have hc := h.cost
  have he : lg (B.wx*B.wy) = lg B.wx + lg B.wy :=
    Real.logb_mul B.wxp.ne' B.wyp.ne'
  rw [he] at hc
  linarith only [hc,h₁,h₂,h₃]

end Box
end
end Sorting
