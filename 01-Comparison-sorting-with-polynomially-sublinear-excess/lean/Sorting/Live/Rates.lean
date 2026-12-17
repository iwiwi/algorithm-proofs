module

public import Sorting.Live.Balance

@[expose] public section

/-!
# Rate, minimum length, and population in each regime
-/

namespace Sorting.Live
open Finset

noncomputable section


open Pooling
variable {C D t B : ℝ}

theorem fast_debt (ht : 0 < t) (hb : 0 < B) (hv : (10:ℝ)^50 ≤ B*t) :
    9/t+B*((4:ℝ)^theta-1) ≤ params.gain*(params.rate*B) := by
  have hh : (4:ℝ)^theta ≤ 1+1/20000 :=
    power_two_bound (by norm_num) (by norm_num : (4:ℝ) ≤ 2^2) fast_p.le
      (by norm_num) (by norm_num [theta])
  have hf := mul_le_mul_of_nonneg_left hh hb.le
  have hz := (div_le_iff₀ ht).mpr (by linarith only [hv] : 9 ≤ B/10^8*t)
  change _ ≤ 1*(1/10000*B)
  linarith only [hf,hz,hb]

theorem slow_debt (ht : 0 < t) (hb : 0 < B) (hv : (10:ℝ)^50 ≤ B*t) :
    9/t+B*((4:ℝ)^Flex.theta-1) ≤ Steady.params.gain*(Steady.params.rate*B) := by
  have hh : (4:ℝ)^Flex.theta ≤ 1+1/10^33 :=
    power_two_bound (by norm_num) (by norm_num : (4:ℝ) ≤ 2^2) Flex.tp.le
      (by norm_num) (by norm_num [Flex.theta])
  have hf := mul_le_mul_of_nonneg_left hh hb.le
  have hz := (div_le_iff₀ ht).mpr (by linarith only [hv] : 9 ≤ B/10^40*t)
  change _ ≤ Stock.base/500*(1/1000*B)
  linarith only [hf,hz,hb,mul_le_mul_of_nonneg_right Fixed.base_lb hb.le]

theorem fast_size (_ht : 0 < t) (hb : 0 < B) (hv : (10:ℝ)^50 ≤ B*t) :
    1/B^7 ≤ t^7 := by
  rw [←one_div_pow]
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hb).mpr (by linarith only [hv])) _

theorem fast_length (hc : 0 < C) (hd : 0 < D) (hn : C ≤ D)
    (h : ratio C D ≤ 1) :
    C ≤ D*(params.rate*value C D)^params.p := by
  have h₀ := div_pos hc hd
  have hu := (div_le_one hd).mpr hn
  have hb : (C/D)^theta ≤ params.rate*value C D := by
    rw [choose_fast hc hd h,ratio_fast hc hd,←mul_assoc,←mul_assoc]
    apply le_mul_of_one_le_left (Real.rpow_nonneg h₀.le _)
    rw [mul_assoc]
    change 1 ≤ 1/10000*(cutoff*scale)
    linarith only [scale_cut]
  rw [mul_comm,←div_le_iff₀ hd]
  apply le_trans _ (pow_le_pow_left₀ (Real.rpow_nonneg h₀.le _) hb _)
  rw [←Real.rpow_mul_natCast h₀.le]
  apply le_trans (Real.rpow_one _).symm.le
  apply Real.rpow_le_rpow_of_exponent_ge h₀ hu
  norm_num [theta,params]

theorem slow_length (hc : 0 < C) (hd : 0 < D) (hn : C ≤ D) (hs : scale ≤ t)
    (h : 1 ≤ ratio C D) :
    C/t ≤ D*(Steady.params.rate*value C D)^Steady.params.p ∧
    1/(Steady.params.rate*value C D)^Steady.params.p ≤ t^7 := by
  have h₀ := mul_pos Steady.params.rate_pos (value_p hc hd)
  have hl : 1/(Steady.params.rate*value C D)^Steady.params.p ≤ t :=
    (one_div_le_one_div_of_le (pow_pos (mul_pos Steady.params.rate_pos cutoff_pos) _)
      (pow_le_pow_left₀ (mul_pos Steady.params.rate_pos cutoff_pos).le
        (mul_le_mul_of_nonneg_left (slow_floor hc hd h) Steady.params.rate_pos.le) _)).trans
        (slow_enough.trans hs)
  have ht := sp.trans_le hs
  have h₁ := (div_le_iff₀ (pow_pos h₀ _)).mp hl
  refine ⟨?_,hl.trans (le_self_pow₀ ((le_trans (by norm_num) scale_first).trans hs) (by decide))⟩
  rw [div_le_iff₀ ht]
  linarith only [hn,mul_le_mul_of_nonneg_left h₁ hd.le]


structure Available (C D L t : ℝ) (H : ℕ) where
  c : Params
  θ : ℝ
  pos : 0 < θ
  support : Support C D θ
  pad : 2*t*(H+1:ℝ) ≤ L*(c.rate*value C D)^c.p
  margin : 1/t ≤ c.rate*value C D
  debt : 9/t + value C D*((4:ℝ)^θ-1) ≤ c.gain*(c.rate*value C D)
  invoke : Single c θ L (value C D) H

theorem available {L : ℝ} {H : ℕ} (hc : 0 < C) (hs : scale ≤ t)
    (hn : C ≤ D) (hl : D ≤ L) (hD : D ≤ C*t^40000)
    (hC : t^10 ≤ C) (hH : (H:ℝ) = t^7) :
    Nonempty (Available C D L t H) := by
  have hd := hc.trans_le hn
  have ht := sp.trans_le hs
  have hu := scale_first.trans hs
  have hu' : 1 ≤ t := by linarith only [hu]
  have hh : 2*t*(H+1:ℝ) ≤ C/t := by
    rw [hH,le_div_iff₀ ht]
    have hm := mul_le_mul_of_nonneg_left (show (4:ℝ) ≤ t by linarith only [hu]) (pow_nonneg ht.le 9)
    linarith only [hC,hm,pow_le_pow_right₀ hu' (by decide : 2 ≤ 9)]
  have hp := value_p hc hd
  have hv := large_price hc hd hs hD
  have hx : (10:ℝ)^50 ≤ L := ((hu.trans (le_self_pow₀ hu' (by decide : (10:ℕ)≠0))).trans hC).trans (hn.trans hl)
  rcases le_total (ratio C D) 1 with h|h
  · refine ⟨params,theta,fast_p,fast_support hc hd h,?_,?_,
      fast_debt ht hp hv,cheap ?_ hp ?_ ?_⟩
    · exact (((hh.trans (div_le_self hc.le hu')).trans (fast_length hc hd hn h))).trans
        (mul_le_mul_of_nonneg_right hl (pow_nonneg (mul_pos params.rate_pos hp).le _))
    · rw [div_le_iff₀ ht]
      change 1 ≤ 1/10000 * _ * t
      linarith only [hv]
    · exact le_trans (by norm_num [params]) hx
    · rw [choose_fast hc hd h]
      exact mul_le_of_le_one_right cutoff_pos.le (Real.rpow_le_one (ratio_p hc hd).le h fast_p.le)
    · rw [hH]
      exact fast_size ht hp hv
  · obtain ⟨ha,hb⟩ := slow_length hc hd hn hs h
    refine ⟨Steady.params,Flex.theta,Flex.tp,slow_support hc hd h,?_,?_,
      slow_debt ht hp hv,steady ?_ hp (value_top _ _) (hb.trans_eq hH.symm)⟩
    · exact (hh.trans ha).trans (mul_le_mul_of_nonneg_right hl
        (pow_nonneg (mul_pos Steady.params.rate_pos hp).le _))
    · rw [div_le_iff₀ ht]
      change 1 ≤ 1/1000 * _ * t
      linarith only [hv]
    · exact le_trans (show (1000:ℝ) ≤ 10^50 by norm_num) hx


end
end Sorting.Live
