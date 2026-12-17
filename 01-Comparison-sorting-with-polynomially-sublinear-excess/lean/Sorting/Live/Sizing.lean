module

public import Sorting.Live.Rates

@[expose] public section

/-!
# Numerical sizes for growing a chain
-/

namespace Sorting.Live
open Finset

noncomputable section


set_option exponentiation.threshold 90000

def groups (t : ℕ) := t^7
def grain (t : ℕ) := t^40000
def batch (t : ℕ) := t^40013
def start (t : ℕ) := t^40020
def density (t : ℕ) := 1/(t:ℝ)^7

structure Sizing (t : ℕ) (N : ℝ) : Prop where
  big : scale ≤ t
  first : (start t:ℝ) ≤ N

namespace Sizing
variable {t : ℕ} {N : ℝ} (s : Sizing t N)

theorem grain_eq (t : ℕ) : (grain t:ℝ) = (t:ℝ)^40000 := by rw [grain,Nat.cast_pow]
theorem batch_eq (t : ℕ) : (batch t:ℝ) = (t:ℝ)^40013 := by rw [batch,Nat.cast_pow]
theorem start_eq (t : ℕ) : (start t:ℝ) = (t:ℝ)^40020 := by rw [start,Nat.cast_pow]
theorem groups_eq (t : ℕ) : (groups t:ℝ) = (t:ℝ)^7 := by rw [groups,Nat.cast_pow]

theorem many (s : Sizing t N) : (10:ℝ)^50 ≤ t := scale_first.trans s.big
theorem ten (s : Sizing t N) : 10 ≤ (t:ℝ) := by linarith only [s.many]
theorem one (s : Sizing t N) : 1 ≤ (t:ℝ) := by linarith only [s.ten]
theorem tp (s : Sizing t N) : 0 < (t:ℝ) := zero_lt_one.trans_le s.one
theorem ng (s : Sizing t N) : 0 < grain t := Nat.pow_pos (Nat.cast_pos.mp s.tp)

include s

theorem log_small : 50000 * lg t + 5 ≤ (t:ℝ) := by
  have hp := div_pos s.tp (by norm_num : (0:ℝ) < 2^40)
  have hl : lg ((t:ℝ)/2^40) ≤ 2*((t:ℝ)/2^40) := by
    unfold lg Real.logb
    rw [div_le_iff₀ (by linarith only [ln2_half] : 0 < Real.log 2)]
    linarith only [mul_le_mul_of_nonneg_right ln2_half hp.le,Real.log_le_sub_one_of_pos hp]
  have he : lg ((t:ℝ)/2^40) = lg t - lg (2^40) := Real.logb_div s.tp.ne' (by norm_num)
  rw [he,lg_two_pow,Nat.cast_ofNat] at hl
  linarith only [hl,s.many]

theorem levels : (t:ℝ)*lg (grain t) ≤ ((t^2:ℕ):ℝ) := by
  rw [Nat.cast_pow,grain_eq,lg,Real.logb_pow,Nat.cast_ofNat,sq]
  apply mul_le_mul_of_nonneg_left _ s.tp.le
  change 40000*lg t ≤ (t:ℝ)
  linarith only [s.log_small,lg_nonneg s.one]

theorem penalty : lg (batch t + 2:ℝ)+1 ≤ t := by
  rw [batch_eq]
  have hp := one_le_pow₀ (n := 40013) s.one
  have he : (t:ℝ)^40013+2 ≤ 2^2*(t:ℝ)^40013 := by linarith only [hp]
  have hl : lg ((2:ℝ)^2*t^40013) = lg (2^2)+lg ((t:ℝ)^40013) :=
    Real.logb_mul (by norm_num) (pow_pos s.tp _).ne'
  rw [lg_two_pow] at hl
  have hy := lg_mono (by positivity) he
  rw [hl,lg,lg,Real.logb_pow,Nat.cast_ofNat,Nat.cast_ofNat] at hy
  have hh := s.log_small
  have hx := lg_nonneg s.one
  unfold lg at hh hx ⊢
  linarith only [hy,hh,hx]

theorem space : 1 ≤ N := (one_le_pow₀ (n := 40020) s.one).trans
    ((start_eq t).symm.le.trans s.first)
theorem np : 0 < N := zero_lt_one.trans_le s.space
theorem dens : 0 < density t := one_div_pos.mpr (pow_pos s.tp _)

theorem mass : (batch t:ℝ) ≤ density t*N := by
  rw [density,one_div,←div_eq_inv_mul,le_div_iff₀ (pow_pos s.tp _),batch_eq,←pow_add]
  exact (start_eq _).symm.le.trans s.first

theorem batch_le : (batch t:ℝ) ≤ N := by
  apply s.mass.trans
  exact mul_le_of_le_one_left s.np.le
    ((one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ s.one)).trans (by norm_num))

theorem coarse : (t:ℝ)^20 ≤ N/grain t := by
  rw [grain_eq,le_div_iff₀ (pow_pos s.tp _),←pow_add]
  exact (start_eq _).symm.le.trans s.first

theorem room {D : ℝ} (h : N/grain t ≤ D) : (2:ℝ)*groups t ≤ density t*D := by
  rw [density,one_div,←div_eq_inv_mul,le_div_iff₀ (pow_pos s.tp _),groups_eq]
  apply le_trans _ (s.coarse.trans h)
  rw [mul_assoc,← pow_add,show 20=6+(7+7) by decide,pow_add (t:ℝ) 6]
  exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [s.ten] : 2 ≤ (t:ℝ))
    (le_self_pow₀ s.one (by decide : (6:ℕ) ≠ 0))) (pow_nonneg s.tp.le _)

end Sizing

end
end Sorting.Live
