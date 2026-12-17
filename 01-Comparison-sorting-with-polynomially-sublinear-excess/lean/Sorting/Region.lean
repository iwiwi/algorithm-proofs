module

public import Sorting.Fixed

@[expose] public section
set_option exponentiation.threshold 5000

/-!
# Comparing powers of the common scale
-/

namespace Sorting.Fixed
noncomputable section
open Stock

structure Region (x b B : ℝ) : Prop where
  pos : 0 < x
  bp : 0 < B
  max : B ≤ 1
  eq : b = rate*B
  low : 1 ≤ b*x^13
  high : b*x^13 ≤ 10000

namespace Region
variable {x b B : ℝ} (h : Region x b B)
include h

theorem small : b ≤ rate := h.eq.trans_le (mul_le_of_le_one_right rp.le h.max)
theorem bh : b ≤ 1/1000 := h.small.trans rs
theorem hp : 0 < b := h.eq.symm ▸ mul_pos rp h.bp
theorem tax : theta*B ≤ 15*b/10^33 := by
  rw [h.eq]
  linarith only [mul_le_mul_of_nonneg_right tr h.bp.le]

theorem big : 10^27 ≤ x := by
  have hh : 1 ≤ rate*x^13 :=
    h.low.trans (mul_le_mul_of_nonneg_right h.small (pow_nonneg h.pos.le _))
  rw [rate,one_div,le_inv_mul_iff₀ (by positivity)] at hh
  apply le_of_pow_le_pow_left₀ (n := 13) (by decide) h.pos.le
  rw [← pow_mul]
  simpa only [mul_one] using hh

theorem one : 1 ≤ x := le_trans (by norm_num) h.big
theorem many {i : ℕ} (hi : 0 < i) : 10^27 ≤ x^i :=
  h.big.trans (le_self_pow₀ h.one hi.ne')

theorem gap {i j : ℕ} (hi : i < j) : 10^27*x^i ≤ x^j := by
  apply (mul_le_mul_of_nonneg_right h.big (pow_nonneg h.pos.le i)).trans
  rw [mul_comm,← pow_succ]
  exact pow_le_pow_right₀ h.one hi

theorem scale {i : ℕ} (hi : i < 13) : b*x^i ≤ 1/10^23 := by
  have hh := mul_le_mul_of_nonneg_left (h.gap hi) h.hp.le
  linarith only [hh,h.high]

theorem inv {i : ℕ} (hi : 13 < i) : 1/x^i ≤ b/10^27 := by
  rw [div_le_div_iff₀ (pow_pos h.pos _) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left (h.gap hi) h.hp.le,h.low]

theorem square : 1/x^26 ≤ b^2 := by
  have hh := (div_le_iff₀ (pow_pos h.pos _)).mpr h.low
  have hs := pow_le_pow_left₀ (by have := h.pos;positivity) hh 2
  rw [one_div_pow,← pow_mul] at hs
  exact hs


theorem coarse : b*(2^76*x^12) ≤ 1 := by
  linarith only [h.scale (i := 12) (by decide)]

theorem charge (dir : Bool) : 100*b*x^10 ≤ (9/4)*b*src dir*x^11 := by
  have hh : 100*x^10 ≤ (9/4)*src dir*x^11 := by
    linarith only [h.gap (i := 10) (j := 11) (by decide),
      mul_le_mul_of_nonneg_right (src_bound dir).1 (pow_nonneg h.pos.le 11),
      pow_nonneg h.pos.le 10]
  linarith only [mul_le_mul_of_nonneg_left hh h.hp.le]

theorem precision (dir : Bool) {u : ℝ} (hu : u ≤ 3*b/10^22) :
    u ≤ (9/4)*b*src dir/10000000 := by
  linarith only [hu,mul_le_mul_of_nonneg_left (src_bound dir).1 h.hp.le,h.hp]

theorem fine (dir : Bool) :
    (9/4)*b*src dir/10000000 ≤ 1/(20*(100000*x^13)) := by
  rw [le_div_iff₀ (mul_pos (by norm_num) (mul_pos (by norm_num) (pow_pos h.pos _)))]
  have hh := mul_le_mul h.high (src_bound dir).2 (src_p dir).le (by norm_num)
  linarith only [hh]

theorem off : 8/x/(2^76*x^12) ≤ 2*b/10^22 := by
  have hp := h.pos
  rw [div_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [h.low]

theorem close (dir : Bool) :
    1/x^26 + 8/x/(2^76*x^12) ≤ (9/4)*b*src dir/10000000 := by
  apply h.precision
  linarith only [h.inv (i := 26) (by decide),h.off,h.hp]

end Region
end
end Sorting.Fixed
