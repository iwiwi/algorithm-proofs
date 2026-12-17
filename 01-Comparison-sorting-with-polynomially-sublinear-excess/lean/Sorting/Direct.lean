module

public import Sorting.Flex

@[expose] public section
set_option exponentiation.threshold 5000

/-!
# Producing the endpoints directly at moderate precision

Use a single dyadic s for the tournament size and endpoint resolution.
In this range the accumulated bias of all winning paths fits the final
tolerance. No comparison to a shared pivot is needed.
-/

namespace Sorting.Direct
noncomputable section
open Tourney Stock

variable {B b x a : ℝ} {j R N M : ℕ} {fresh : Bool}

structure Range (x b B : ℝ) : Prop where
  bp : 0 < B
  bs : B ≤ 1
  rate : b = (1/1000)*B
  lower : 1/10^354 ≤ b
  low : 50000 ≤ b*x
  high : b*x ≤ 100000

theorem dyadic (hb : 0 < b) (hs : b ≤ 1/1000) :
    ∃ j : ℕ, 0 < j ∧ 50000 ≤ b*(size j:ℝ) ∧ b*(size j:ℝ) ≤ 100000 := by
  have hh : 1 ≤ 50000/b := (le_div_iff₀ hb).mpr (by linarith only [hs])
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near hh (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ hb] at hi
  rw [div_lt_iff₀ hb] at hi'
  refine ⟨i+1,Nat.succ_pos _,?_⟩
  rw [size,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
  exact ⟨hi'.le,by rw [pow_succ];linarith only [hi]⟩

namespace Range
variable (h : Range x b B)
include h

theorem pos : 0 < b := lt_of_lt_of_le (by norm_num) h.lower
theorem small : b ≤ 1/1000 := by rw [h.rate];linarith only [h.bs]
theorem big : 10^7 ≤ x := by
  apply (mul_le_mul_iff_of_pos_left h.pos).mp
  linarith only [h.small,h.low]
theorem one : 1 ≤ x := le_trans (by norm_num) h.big
theorem xp : 0 < x := zero_lt_one.trans_le h.one
theorem tax : Flex.theta*B ≤ 15*b/10^33 := by rw [h.rate,Flex.theta];apply le_of_eq;ring

theorem depth (hs : (size j:ℝ) = x) : (j:ℝ)+1 ≤ 2000 := by
  have hh : j < 2000 := by
    by_contra! hn
    have hl : (2:ℝ)^2000 ≤ x := by
      rw [← hs,size,Nat.cast_pow,Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hn
    have hx := mul_le_mul h.lower hl (by positivity) h.pos.le
    have ht : 100000 < (1:ℝ)/10^354*2^2000 := by norm_num
    exact (not_lt_of_ge h.high) (ht.trans_le hx)
  exact_mod_cast Nat.succ_le_of_lt hh

theorem eta : 1/x^5 ≤ b/10^32 := by
  have hh := mul_le_mul h.low (pow_le_pow_left₀ (by norm_num) h.big 4)
    (by positivity) (by have := h.low;linarith)
  have := h.xp
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hh,h.pos,this]

theorem finance (ha : first ≤ a) (ha' : a ≤ second)
    (ha₁ : base ≤ a*credit fresh/2) (htight : fresh = true → a = first) :
    10*(H+3*K)*Flex.theta*B + 12*(b*a)^2 + 20*(1/x^5) ≤ b*a*credit fresh/2 := by
  have ht := mul_le_mul_of_nonneg_right Fixed.overhead (mul_pos Flex.tp h.bp).le
  have hm := mul_le_mul_of_nonneg_right h.small h.pos.le
  have he := mul_le_mul_of_nonneg_left (Fixed.base_lb.trans ha₁) h.pos.le
  cases fresh
  · have hv : 12*(b*a)^2 ≤ (1/10^10)*(b*a) := by
      have hp := mul_pos h.pos (first_p.trans_le ha)
      have hh := mul_le_mul h.small ha' (first_p.le.trans ha) (by norm_num)
      rw [Fixed.second_eq] at hh
      linarith only [mul_le_mul_of_nonneg_left hh hp.le,hp]
    change _ ≤ b*a*(1/10^8)/2
    change b*(2/10^26) ≤ b*(a*(1/10^8)/2) at he
    linarith only [ht,h.tax,h.eta,hv,he,h.pos]
  · have hh : a ≤ 1/10^19 := by
      rw [htight rfl,first,Fixed.second_eq]
      norm_num [credit]
    have hv := pow_le_pow_left₀ (mul_nonneg h.pos.le (first_p.le.trans ha))
      (mul_le_mul_of_nonneg_left hh h.pos.le) 2
    linarith only [ht,h.tax,h.eta,hv,hm,he,h.pos]

theorem budget (ha : first ≤ a) (ha' : a ≤ second) (ha₁ : base ≤ a*credit fresh/2) (htight : fresh = true → a = first)
    (hj : 0 < j) (hs : (size j:ℝ) = x) (hp : 0 < M) (hm : (M:ℝ) = 128*x) :
    Budget j B Flex.theta (b*a) (blur M) (1/x^5) fresh := by
  refine ⟨h.bp.le,Flex.tp.le,Flex.tiny,by linarith only [Flex.ts],hj,
    mul_pos h.pos (first_p.trans_le ha),?_,?_,?_,h.finance ha ha' ha₁ htight⟩
  · have ht := mul_le_mul_of_nonneg_left ha' (mul_pos h.pos h.xp).le
    rw [hs]
    rw [Fixed.second_eq] at ht
    linarith only [h.high,ht]
  · have ht := mul_le_mul_of_nonneg_left ha' h.pos.le
    rw [Fixed.second_eq] at ht
    have hh := mul_le_mul ht (h.depth hs) (by positivity) (by have := h.pos;positivity)
    rw [blur,div_div,le_div_iff₀ (by positivity),hm]
    linarith only [mul_le_mul_of_nonneg_right hh h.xp.le,h.high]
  · rw [div_le_iff₀ (mul_pos (by norm_num) (blur_pos hp)),blur,div_div,
      ← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),hm]
    have he : (size (8*j):ℝ) = x^8 := by
      rw [← hs,size,size,mul_comm 8 j,pow_mul,Nat.cast_pow (2^j:ℕ)]
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h.big h.xp.le,
      pow_le_pow_right₀ h.one (show 2 ≤ 8 by decide),h.xp]

end Range

end
end Sorting.Direct
