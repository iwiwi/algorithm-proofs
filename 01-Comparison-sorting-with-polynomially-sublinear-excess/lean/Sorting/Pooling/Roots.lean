module

public import Sorting.Pooling.Schedule
public import Sorting.FineRoot

@[expose] public section

/-!
# Small root-rounding errors for fractional powers
-/

namespace Sorting.Pooling
open Finset

noncomputable section

namespace Roots
variable {t x δ : ℝ} {j r : ℕ}

theorem ceil_rate (ht : (10:ℝ)^100 ≤ t)
    (hr : (j:ℝ)^(r:ℝ)⁻¹ ≤ t+1) (hp : 0 < r) (hd : 0 ≤ δ)
    (hδ : r*δ ≤ 1) : (j:ℝ)^δ ≤ t^((r:ℝ)*δ+1/10^42) := by
  let d := (r:ℝ)*δ
  have ht₁ := Fine.large ht
  have ht' := zero_lt_one.trans_le ht₁
  have hj : (j:ℝ) ≤ (t+1)^r := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) j) _) hr r
    rwa [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hp.ne'] at h
  have hi : 1/t ≤ 1/10^42 := one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num) ht)
  have he : t+1 = t*(1+1/t) := by field_simp
  apply le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hj hd)
  rw [← Real.rpow_natCast_mul (by positivity),he,Real.mul_rpow ht'.le (by positivity),
    Real.rpow_add ht']
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht'.le _)
  have h₁ : 1 ≤ 1+1/t := le_add_of_nonneg_right (by positivity)
  apply le_trans (Real.rpow_le_rpow_of_exponent_le h₁ hδ)
  rw [Real.rpow_one]
  exact (add_le_add le_rfl hi).trans (Fine.slack ht le_rfl)

theorem rate (ht : (10:ℝ)^100 ≤ t) (hj : 0 < j) (hr : (j:ℝ)^(r:ℝ)⁻¹ ≤ t+1)
    (hp : 0 < r) (hd : 0 ≤ δ) (hx : x ≤ 1/2) (hδ : 2/10^42 ≤ x-r*δ) :
    (j:ℝ)*(1/t^x + 2/t) ≤ (j:ℝ)^(1-δ) := by
  have ht' := zero_lt_one.trans_le (Fine.large ht)
  have hj' := Nat.cast_pos (α := ℝ) |>.mpr hj
  rw [Real.rpow_sub hj',Real.rpow_one,le_div_iff₀ (by positivity),mul_assoc]
  apply mul_le_of_le_one_right hj'.le
  exact (mul_le_mul_of_nonneg_left (ceil_rate ht hr hp hd (by linarith only [hx,hδ]))
    (by positivity : 0 ≤ 1/t^x+2/t)).trans (Fine.save ht hx (by linarith only [hδ]))

end Roots

end
end Sorting.Pooling
