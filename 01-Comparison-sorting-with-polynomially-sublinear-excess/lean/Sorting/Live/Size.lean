module

public import Sorting.Live.Supply

@[expose] public section

/-!
# Explicit constants for the two capital regimes
-/

namespace Sorting.Live
open Finset

noncomputable section


open Pooling
set_option exponentiation.threshold 2000

def blocks : ℕ := 17*10^29
def base : ℕ := (2^200)^1000
def scale : ℝ := (base:ℝ)^blocks
def degree : ℕ := 40022

theorem base_one : (10:ℝ)^50 ≤ base := by
  unfold base
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact (show (10:ℝ)^50 ≤ 2^200 by norm_num).trans
    (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))

theorem base_big : 1 ≤ (base:ℝ) := le_trans (by norm_num) base_one
theorem base_p : 0 < (base:ℝ) := zero_lt_one.trans_le base_big

theorem scale_eq_aux (a b : ℕ) : ((a^b:ℕ):ℝ) = (a:ℝ)^b := by rw [Nat.cast_pow]

theorem scale_eq : (scale:ℝ) = (base:ℝ)^blocks := rfl

theorem scale_nat : ∃ w : ℕ, (w:ℝ) = scale := ⟨_,scale_eq_aux base blocks⟩

theorem scale_big : (base:ℝ) ≤ scale := by
  rw [scale_eq]
  exact le_self_pow₀ base_big (by decide)

theorem sp : 0 < (scale:ℝ) := base_p.trans_le scale_big

theorem cutoff_eq : cutoff = 1/(base:ℝ) := by
  unfold base
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  rfl

theorem scale_cut : (10:ℝ)^50 ≤ cutoff*scale := by
  rw [cutoff_eq,one_div,←div_eq_inv_mul,le_div_iff₀ base_p,scale_eq]
  exact (mul_le_mul_of_nonneg_right base_one base_p.le).trans
    ((sq (base:ℝ)).symm.le.trans (pow_le_pow_right₀ base_big (by decide)))

theorem scale_first : (10:ℝ)^50 ≤ scale := base_one.trans scale_big

theorem fast_p : 0 < theta := by norm_num [theta]
theorem slow : Flex.theta ≤ theta := by norm_num [theta,Flex.theta]

theorem high_reserve :
    (1:ℝ) ≤ cutoff * ((scale:ℝ)^40000) ^ Flex.theta := by
  rw [scale_eq,←pow_mul,←Real.rpow_natCast_mul base_p.le,cutoff_eq,
    one_div,←div_eq_inv_mul,one_le_div base_p]
  apply le_trans (Real.rpow_one _).symm.le
  apply Real.rpow_le_rpow_of_exponent_le base_big
  norm_num [blocks,Flex.theta]

theorem slow_enough : 1/(Steady.params.rate*cutoff)^Steady.params.p ≤ (scale:ℝ) := by
  have he : Steady.params.rate = 1/1000 := rfl
  have hs : 1/(Steady.params.rate*cutoff) ≤ (base:ℝ)^2 := by
    rw [he,cutoff_eq]
    have hb := base_p
    field_simp
    linarith only [base_one]
  rw [← one_div_pow,scale_eq]
  have hr := Steady.params.rate_pos
  have hp := cutoff_pos
  apply le_trans (pow_le_pow_left₀ (by positivity) hs _)
  rw [←pow_mul]
  exact pow_le_pow_right₀ base_big (by change 2*(2*10^8) ≤ blocks;decide)

end
end Sorting.Live
