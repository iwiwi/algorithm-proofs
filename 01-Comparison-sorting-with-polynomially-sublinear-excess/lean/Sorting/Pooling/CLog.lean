module

public import Sorting.Pooling.CPrice
public import Sorting.Pooling.Produce

@[expose] public section

/-!
# A single change of coefficient for the logarithm
-/

namespace Sorting.Crown
open Tourney
open Finset

noncomputable section


open Pooling (theta power_two_bound log_two ln_positive)

variable {z x L B : ℝ}

theorem log_below (hz : 0 < z) : z-1 ≤ Real.log z * z := by
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at he
  linarith only [mul_le_mul_of_nonneg_right he hz.le,inv_mul_cancel₀ hz.ne']

theorem tail_above (hz : 106/100 ≤ z) : 50000000*(z-1)^2 ≤ z^250 := by
  have hp : 0 < z := by linarith only [hz]
  have ht := one_add_mul_le_pow (show -2 ≤ z-1 by linarith only [hz]) 17
  rw [add_sub_cancel] at ht
  have hn : 17*(z-1) ≤ z^17 := by norm_num at ht;linarith only [ht]
  have he : (200000:ℝ) ≤ z^216 := le_trans (by norm_num)
    (pow_le_pow_left₀ (by norm_num) hz _)
  have hs : (17*(z-1))^2 ≤ (z^17)^2 :=
    pow_le_pow_left₀ (by linarith only [hz]) hn _
  have hh := mul_le_mul he hs (sq_nonneg _) (pow_nonneg hp.le _)
  rw [← pow_mul,←pow_add] at hh
  exact le_trans (show 50000000*(z-1)^2 ≤ 200000*(17*(z-1))^2 by
    linarith only [sq_nonneg (z-1)]) hh

theorem log_tilt (hz : 1 ≤ z) :
    z-1 ≤ 106/100*Real.log z + z^250/50000000 := by
  have hp := zero_lt_one.trans_le hz
  have hl := log_below hp
  have hn := Real.log_nonneg hz
  rcases le_total z (106/100) with h|h
  · linarith only [hl,mul_le_mul_of_nonneg_left h hn,pow_nonneg hp.le 250]
  · have hh := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hp) (sub_nonneg.mpr hz)
    linarith only [hl,hh,tail_above h,hn]

theorem theta_p : 0 < theta := by norm_num [theta]

theorem tilted (hx : 1 ≤ x) :
    x^theta-1 ≤ 106/100*theta*(7/10)*lg x + x^eta/50000000 := by
  have hp := zero_lt_one.trans_le hx
  have he := log_tilt (Real.one_le_rpow hx theta_p.le)
  rw [Real.log_rpow hp,←Real.rpow_mul_natCast hp.le,
    show theta*((250:ℕ):ℝ) = eta by norm_num [theta,eta]] at he
  have hl := lg_nonneg hx
  have hn : Real.log x = lg x * Real.log 2 := (div_mul_cancel₀ _ ln_positive.ne').symm
  rw [hn] at he
  linarith only [he,mul_le_mul_of_nonneg_left log_two (mul_nonneg theta_p.le hl)]

theorem input_power (hL : 1/200 ≤ L) : (1/L)^theta ≤ 1001/1000 := by
  have hp : 0 < L := by linarith only [hL]
  rw [show (1001:ℝ)/1000 = 1+1/1000 by norm_num]
  exact power_two_bound (by positivity) (k := 8) (by
    rw [div_le_iff₀ hp];norm_num;linarith only [hL]) theta_p.le
    (by norm_num) (by norm_num [theta])

theorem surcharge (hL : 1/200 ≤ L) (hx : 1 ≤ x) (hB : 0 < B) :
    B*(1/L)^theta*(x^theta-1) ≤
      (3/4*theta*B)*lg x + B/20000000*x^eta := by
  have hp := zero_lt_one.trans_le hx
  have he := mul_le_mul (input_power hL) (tilted hx)
    (sub_nonneg.mpr (Real.one_le_rpow hx theta_p.le)) (by norm_num)
  have hw := mul_le_mul_of_nonneg_left he hB.le
  linarith only [hw,mul_nonneg (mul_nonneg theta_p.le hB.le) (lg_nonneg hx),
    mul_nonneg hB.le (Real.rpow_nonneg hp.le eta)]

end
end Sorting.Crown
