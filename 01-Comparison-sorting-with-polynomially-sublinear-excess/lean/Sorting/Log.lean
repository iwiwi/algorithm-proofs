module

public import Sorting.Span

@[expose] public section

namespace Sorting
noncomputable section

theorem cost_le {U V e : ℝ} {d : ℕ} (hU : 0 < U) (hV : 0 < V)
    (h : 2^d*V ≤ (1+e)*U) :
    ((d:ℝ) + lg V - lg U)*Real.log 2 ≤ e := by
  have hp : 0 < ((2:ℝ)^d*V)/U := by positivity
  have he := Real.log_le_sub_one_of_pos hp
  have hl : ((2:ℝ)^d*V)/U ≤ 1+e := (div_le_iff₀ hU).mpr h
  rw [Real.log_div (by positivity) hU.ne',Real.log_mul (by positivity) hV.ne',Real.log_pow] at he
  rw [logCost_bits,div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne',logCost]
  linarith only [he,hl]

theorem cost_plus {U V e : ℝ} {d : ℕ} (hU : 0 < U) (hV : 0 < V)
    (h : 2^d*V ≤ (1+e)*U) (he : 0 ≤ e) :
    (d:ℝ) + lg V - lg U ≤ 2*e := by
  apply (mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
  linarith only [cost_le hU hV h,mul_le_mul_of_nonneg_left ln2_half he]

theorem cost_minus {U V e : ℝ} {d : ℕ} (hU : 0 < U) (hV : 0 < V)
    (h : 2^d*V ≤ (1-e)*U) (he : 0 ≤ e) :
    (d:ℝ) + lg V - lg U ≤ -e := by
  apply (mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
  rw [sub_eq_add_neg] at h
  linarith only [cost_le hU hV h,mul_le_mul_of_nonneg_left Box.ln2_le he]

theorem mark_price {b : ℝ} (k : ℕ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    (k:ℝ) ≤ lg ((1-b)*2^k) + 4*b := by
  have hp : 0 < 1-b := by linarith
  have h : (2:ℝ)^0*2^k ≤ (1+2*b)*((1-b)*2^k) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have he := cost_plus (mul_pos hp (by positivity)) (by positivity) h (by positivity)
  rw [lg_two_pow,Nat.cast_zero] at he
  linarith only [he]

end
end Sorting
