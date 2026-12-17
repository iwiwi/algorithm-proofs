module

public import Sorting.Live.Size

@[expose] public section

/-!
# An allowance that changes exponent once
-/

namespace Sorting.Live
open Finset

noncomputable section


open Pooling

/-- C is the smallest nominal search length. -/
def ratio (C D : ℝ) := (scale:ℝ)^40000*(C/D)
def value (C D : ℝ) :=
  min 1 (min (cutoff*(ratio C D)^theta) (cutoff*(ratio C D)^Flex.theta))

variable {C D E θ : ℝ}

theorem ratio_p (hc : 0 < C) (hd : 0 < D) : 0 < ratio C D :=
  mul_pos (pow_pos sp _) (div_pos hc hd)

theorem value_p (hc : 0 < C) (hd : 0 < D) : 0 < value C D := by
  have := cutoff_pos
  have := ratio_p hc hd
  unfold value
  positivity

theorem value_top (C D : ℝ) : value C D ≤ 1 := min_le_left _ _

theorem ratio_fast (hc : 0 < C) (hd : 0 < D) :
    (ratio C D)^theta = scale*(C/D)^theta := by
  rw [ratio,Real.mul_rpow (pow_nonneg sp.le _) (div_pos hc hd).le,
    ←Real.rpow_natCast_mul sp.le,show ((40000:ℕ):ℝ)*theta = 1 by norm_num [theta],
    Real.rpow_one]

theorem choose_fast (hc : 0 < C) (hd : 0 < D) (ht : ratio C D ≤ 1) :
    value C D = cutoff*(ratio C D)^theta := by
  have hp := ratio_p hc hd
  have hh := Real.rpow_le_rpow_of_exponent_ge hp ht slow
  unfold value
  rw [min_eq_left (mul_le_mul_of_nonneg_left hh cutoff_pos.le)]
  exact min_eq_right ((mul_le_of_le_one_right cutoff_pos.le
    (Real.rpow_le_one hp.le ht fast_p.le)).trans (cutoff_small.trans (by norm_num)))

theorem choose_slow (_hc : 0 < C) (_hd : 0 < D) (ht : 1 ≤ ratio C D) :
    value C D = min 1 (cutoff*(ratio C D)^Flex.theta) := by
  unfold value
  rw [min_eq_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht slow) cutoff_pos.le)]

theorem floor_price (hc : 0 < C) : value C C = 1 := by
  have ht : ratio C C = scale^40000 := by rw [ratio,div_self hc.ne',mul_one]
  have hp : 1 ≤ ratio C C := ht ▸ one_le_pow₀ (le_trans (by norm_num) scale_first)
  rw [choose_slow hc hc hp,ht,min_eq_left high_reserve]

def Support (C D θ : ℝ) : Prop :=
  ∀ E : ℝ, 0 < E → E ≤ D → value C E ≤ value C D * (D/E)^θ

theorem support_aux (hc : 0 < C) (hd : 0 < D) (hp : 0 < θ)
    (hl : ∀ E, value C E ≤ cutoff*(ratio C E)^θ)
    (hh : value C D = 1 ∨ value C D = cutoff*(ratio C D)^θ) : Support C D θ := by
  intro E he h
  rcases hh with hh|hh
  · rw [hh,one_mul]
    exact (value_top _ _).trans (Real.one_le_rpow ((one_le_div he).mpr h) hp.le)
  rw [hh,mul_assoc,←Real.mul_rpow (ratio_p hc hd).le (div_pos hd he).le,
    ratio,mul_assoc,div_mul_div_cancel₀ hd.ne']
  exact hl E

theorem fast_support (hc : 0 < C) (hd : 0 < D) (ht : ratio C D ≤ 1) :
    Support C D theta :=
  support_aux hc hd fast_p (fun _ => (min_le_right _ _).trans (min_le_left _ _))
    (.inr (choose_fast hc hd ht))

theorem slow_support (hc : 0 < C) (hd : 0 < D) (ht : 1 ≤ ratio C D) :
    Support C D Flex.theta := by
  apply support_aux hc hd Flex.tp (fun _ => (min_le_right _ _).trans (min_le_right _ _))
  rw [choose_slow hc hd ht]
  exact min_choice _ _


variable {t : ℝ}

theorem slow_floor (hc : 0 < C) (hd : 0 < D) (ht : 1 ≤ ratio C D) :
    cutoff ≤ value C D := by
  rw [choose_slow hc hd ht]
  exact le_min (cutoff_small.trans (by norm_num)) (le_mul_of_one_le_right cutoff_pos.le
    (Real.one_le_rpow ht Flex.tp.le))

theorem reward_eq (hp : 0 < t) :
    (1/t^40000)^theta = 1/t := by
  rw [Real.div_rpow zero_le_one (pow_nonneg hp.le _),Real.one_rpow,
    ←Real.rpow_natCast_mul hp.le,show ((40000:ℕ):ℝ)*theta = 1 by norm_num [theta],
    Real.rpow_one]

theorem large_price (hc : 0 < C) (hd : 0 < D) (hs : scale ≤ t)
    (hr : D ≤ C*t^40000) :
    10^50 ≤ value C D * t := by
  have hp := sp.trans_le hs
  rcases le_total (ratio C D) 1 with h|h
  · rw [choose_fast hc hd h,ratio_fast hc hd,←mul_assoc]
    apply scale_cut.trans
    rw [mul_assoc]
    apply le_mul_of_one_le_right (mul_pos cutoff_pos sp).le
    apply (div_le_iff₀ hp).mp
    rw [← reward_eq hp]
    exact Real.rpow_le_rpow (by positivity)
      ((div_le_div_iff₀ (by positivity) hd).mpr (by rwa [one_mul])) fast_p.le
  · exact scale_cut.trans (mul_le_mul (slow_floor hc hd h) hs sp.le (value_p hc hd).le)

theorem initial_price (hc : 0 < C) (hd : 0 < D) (hp : 0 < t)
    (he : D = C*t^40000) :
    value C D ≤ scale/t := by
  apply le_trans (b := cutoff*(ratio C D)^theta)
    ((min_le_right _ _).trans (min_le_left _ _))
  rw [ratio_fast hc hd,he,show C/(C*t^40000) = 1/t^40000 by field_simp,reward_eq hp,
    ←mul_div_assoc,mul_one]
  exact mul_le_of_le_one_left (div_pos sp hp).le (cutoff_small.trans (by norm_num))


end
end Sorting.Live
