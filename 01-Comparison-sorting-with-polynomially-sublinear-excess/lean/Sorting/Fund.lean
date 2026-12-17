module

public import Sorting.Region

@[expose] public section
set_option exponentiation.threshold 5000

/-!
# Funding the three kinds of tournament
-/

namespace Sorting.Fixed
noncomputable section
open Stock Tourney

theorem overhead : 10*(H+3*K) ≤ 1210000 := by norm_num [H,K]

namespace Region
variable {x b B a : ℝ} {j M : ℕ} {fresh : Bool} (h : Region x b B)
include h

theorem small_fee :
    10*(H+3*K)*theta*B + 12*b^2 + 20*(1/x^26) ≤ base*b := by
  have hh := mul_le_mul_of_nonneg_right overhead (mul_pos tp h.bp).le
  have ht : b ≤ 1/10^35 := h.small.trans (by norm_num [rate])
  have hb := mul_le_mul_of_nonneg_right base_lb h.hp.le
  linarith only [hh,h.tax,h.square,hb,mul_le_mul_of_nonneg_right ht h.hp.le,h.hp]

theorem finance (ha : first ≤ a) (ha' : a ≤ second)
    (ha₁ : base ≤ a*credit fresh/2) :
    10*(H+3*K)*theta*B + 12*(b*a)^2 + 20*(1/x^26) ≤ b*a*credit fresh/2 := by
  have hh : b*a ≤ b :=
    mul_le_of_le_one_right h.hp.le (ha'.trans (c23.trans (c34.trans cmax1)))
  have hv := pow_le_pow_left₀ (mul_nonneg h.hp.le (first_p.le.trans ha)) hh 2
  linarith only [hv,h.small_fee,mul_le_mul_of_nonneg_left ha₁ h.hp.le]

theorem displacement (ha' : a ≤ second) (hj : (j:ℝ)+1 ≤ x/10^20)
    (hp : 0 < M) (hm : (M:ℝ) ≤ 10^25*x^12) :
    4*(b*a)*((j:ℝ)+1) ≤ blur M := by
  have ht := mul_le_mul_of_nonneg_left ha' h.hp.le
  rw [second_eq] at ht
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 4 by norm_num)) hj
    (by positivity) (by have := h.hp;positivity)
  have hc := mul_le_mul hh hm (by positivity) (by have := h.hp;have := h.pos;positivity)
  rw [blur,div_div,le_div_iff₀ (by positivity)]
  linarith only [h.high,hc]

theorem lipschitz (hp : 0 < M) (hm : (M:ℝ) ≤ 10^25*x^12)
    (hh : (size (8*j):ℝ) = x^24) : 1/(2*blur M) ≤ (size (8*j):ℝ) := by
  rw [hh,div_le_iff₀ (mul_pos (by norm_num) (blur_pos hp)),blur,div_div,
    ← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hm,h.gap (i := 12) (j := 18) (by decide),
    h.gap (i := 18) (j := 24) (by decide),pow_nonneg h.pos.le 12]

theorem budget (ha : first ≤ a) (ha' : a ≤ second) (ha₁ : base ≤ a*credit fresh/2)
    (hj : 0 < j) (hj' : (j:ℝ)+1 ≤ x/10^20) (hs : (size j:ℝ) = x^3)
    (hh : (size (8*j):ℝ) = x^24) (hp : 0 < M) (hm : (M:ℝ) ≤ 10^25*x^12) :
    Budget j B theta (b*a) (blur M) (1/x^26) fresh := by
  refine ⟨h.bp.le,tp.le,tiny,by linarith only [ts],hj,mul_pos h.hp (first_p.trans_le ha),
    ?_,h.displacement ha' hj' hp hm,h.lipschitz hp hm hh,h.finance ha ha' ha₁⟩
  rw [hs]
  have he : b*a ≤ b :=
    mul_le_of_le_one_right h.hp.le (ha'.trans (c23.trans (c34.trans cmax1)))
  linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg h.pos.le 3),
    h.scale (i := 3) (by decide)]

end Region
end
end Sorting.Fixed
