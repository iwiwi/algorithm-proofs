module

public import Sorting.FinePlan

@[expose] public section

/-!
# Rounding the grid size without a leading constant
-/

namespace Sorting.Fine
noncomputable section

variable {t x y z : ℝ} {j a : ℕ}

theorem large (ht : (10:ℝ)^100 ≤ t) : 1 ≤ t := le_trans (by norm_num) ht

theorem slack (ht : (10:ℝ)^100 ≤ t) (hd : 1/10^42 ≤ z) :
    1 + 1/10^42 ≤ t^z := by
  have hp := zero_lt_one.trans_le (large ht)
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2^2)
    (show (2:ℝ)^2 ≤ t by linarith only [ht])
  rw [Real.log_pow,Nat.cast_ofNat] at hh
  have hl : 1 ≤ Real.log t := by linarith only [hh,ln2_half]
  rw [Real.rpow_def_of_pos hp]
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [hd,le_mul_of_one_le_left (show 0 ≤ z by linarith only [hd]) hl]

theorem residue (ht : (10:ℝ)^100 ≤ t) (hx : x ≤ 1/2) : 2*t^x ≤ t/10^42 := by
  have hp := zero_lt_one.trans_le (large ht)
  have hv := Real.rpow_le_rpow_of_exponent_le (large ht) hx
  have hm : (10:ℝ)^50 ≤ t^(1/2:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast hp.le,← pow_mul,show (1:ℝ)/2*↑(2:ℕ) = 1 by norm_num,Real.rpow_one]
    exact ht
  have hh : t^(1/2:ℝ) * t^(1/2:ℝ) = t := by
    rw [← Real.rpow_add hp,show (1:ℝ)/2+1/2 = 1 by norm_num,Real.rpow_one]
  linarith only [hv,hh,mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hp.le (1/2:ℝ)),
    Real.rpow_nonneg hp.le (1/2:ℝ)]

theorem save (ht : (10:ℝ)^100 ≤ t) (hx : x ≤ 1/2)
    (hy : 1/10^42 ≤ x-y) :
    (1/t^x+2/t) * t^y ≤ 1 := by
  have hp := zero_lt_one.trans_le (large ht)
  have hs := slack ht hy
  rw [Real.rpow_sub hp,le_div_iff₀ (by positivity)] at hs
  have hh : 1/t^x + 2/t ≤ (1+1/10^42)/t^x := by
    rw [add_div]
    apply add_le_add le_rfl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [residue ht hx]
  apply le_trans (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hp.le y))
  rwa [div_mul_eq_mul_div,div_le_one (by positivity)]

theorem root_price (ht : (10:ℝ)^100 ≤ t) (hr : (j:ℝ)^(↑(a*12:ℕ):ℝ)⁻¹ ≤ t+1)
    (ha : 0 < a) (hz : 0 ≤ z) :
    (j:ℝ)^z ≤ t^((a:ℝ)*(13*z)) := by
  have hp := zero_lt_one.trans_le (large ht)
  have he : (j:ℝ) ≤ (2*t)^(a*12) := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) j) _)
      (hr.trans (show t+1 ≤ 2*t by linarith only [large ht])) (a*12)
    rwa [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)] at h
  have hm : (j:ℝ) ≤ (t^a)^13 := by
    apply he.trans
    rw [← pow_mul t a 13,mul_comm a 13,pow_mul t 13 a,mul_comm a 12,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_pow,pow_succ t 12,mul_comm (t^12)]
    exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (pow_nonneg hp.le _)
  apply le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hm hz)
  rw [Real.rpow_natCast_mul hp.le,show (13:ℝ) = (↑(13:ℕ):ℝ) by norm_num,
    Real.rpow_natCast_mul (pow_nonneg hp.le _)]

theorem rate (ht : (10:ℝ)^100 ≤ t) (hj : 0 < j)
    (hr : (j:ℝ)^(↑(a*12:ℕ):ℝ)⁻¹ ≤ t+1) (ha : 0 < a)
    (hz : 0 ≤ z) (hx : (a:ℝ)*x ≤ 1/2)
    (hd : 1/10^42 ≤ (a:ℝ)*x-(a:ℝ)*(13*z)) :
    (j:ℝ) * (1/(t^a)^x + 2/t) ≤ (j:ℝ)^(1-z) := by
  have hp := zero_lt_one.trans_le (large ht)
  have hj' := Nat.cast_pos (α := ℝ) |>.mpr hj
  rw [Real.rpow_sub hj',Real.rpow_one,le_div_iff₀ (by positivity),
    ← Real.rpow_natCast_mul hp.le,mul_assoc]
  apply mul_le_of_le_one_right hj'.le
  exact (mul_le_mul_of_nonneg_left (root_price ht hr ha hz)
    (by positivity : 0 ≤ 1/t^((a:ℝ)*x)+2/t)).trans (save ht hx hd)

end
end Sorting.Fine
