module

public import Sorting.Span

@[expose] public section

/-!
# Elementary numerical log and power estimates
-/

namespace Sorting.Pooling
open Finset

noncomputable section

theorem log_two : Real.log 2 ≤ 7/10 := by
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (by norm_num : (2:ℝ) ≤ (101/100)^70)
  rw [Real.log_pow] at he
  norm_num at he
  linarith only [he,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 101/100)]

theorem ln_positive : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem small_power {x θ d : ℝ} (hx : 0 < x) (_ht : 0 ≤ θ)
    (hd : 0 ≤ d) (h : θ*Real.log x*(1+d) ≤ d) : x^θ ≤ 1+d := by
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx θ) (by positivity)).mp
  rw [Real.log_rpow hx]
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+d)⁻¹)
  rw [Real.log_inv] at he
  apply (mul_le_mul_iff_of_pos_right (by positivity : (0:ℝ) < 1+d)).mp
  linarith only [h,mul_le_mul_of_nonneg_right he (show 0 ≤ 1+d by positivity),
    inv_mul_cancel₀ (show 1+d ≠ 0 by positivity)]

theorem power_two_bound {x θ d : ℝ} {k : ℕ} (hx : 0 < x) (h : x ≤ (2:ℝ)^k)
    (ht : 0 ≤ θ) (hd : 0 ≤ d) (he : θ*((k:ℝ)*(7/10))*(1+d) ≤ d) : x^θ ≤ 1+d := by
  have hu := Real.log_le_log hx h
  rw [Real.log_pow] at hu
  apply small_power hx ht hd
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg _))) ht)
    (by positivity)).trans he

end
end Sorting.Pooling
