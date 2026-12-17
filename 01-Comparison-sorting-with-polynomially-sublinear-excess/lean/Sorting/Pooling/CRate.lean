module

public import Sorting.Pooling.CRetention
public import Sorting.Pooling.PairPrice

@[expose] public section

/-!
# Short intervals and prices for blocks
-/

namespace Sorting.Crown
open Tourney
open Finset

noncomputable section

def eta : ℝ := 1/160
def fade (j : ℕ) : ℝ := (3/4)^j
def capUp (j : ℕ) : ℝ := 1+45/100*(fade j)^2
def capCost (j : ℕ) : ℝ := 23/1000*(fade j)^2
def spanUp (j : ℕ) : ℝ := 145/100*(103/100)^j
def spanCost : ℝ := 23/1000
def passUp : ℝ := 1005/1000

open Pooling (work work_nn pace power_two_bound)

theorem eta_pos : 0 < eta := by norm_num [eta]
theorem fade_p (j : ℕ) : 0 < fade j := by unfold fade;positivity
theorem fade_le (j : ℕ) : fade j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem fade_sq (j : ℕ) : fade j ^ 2 ≤ 1 := pow_le_one₀ (fade_p _).le (fade_le _)
theorem capUp_p (j : ℕ) : 0 < capUp j := by unfold capUp;positivity
theorem capCost_nn (j : ℕ) : 0 ≤ capCost j := by unfold capCost;positivity
theorem spanUp_p (j : ℕ) : 0 < spanUp j := by unfold spanUp;positivity
theorem spanCost_p : 0 < spanCost := by norm_num [spanCost]
theorem passUp_p : 0 < passUp := by norm_num [passUp]

theorem fade_pay (j : ℕ) : 70+4*(j:ℝ) ≤ 70 * ((size j:ℝ) * fade j ^ 2) := by
  induction j with
  | zero => norm_num [fade,size]
  | succ j ih =>
    rw [size_succ, Nat.cast_mul,Nat.cast_succ,show fade (j+1) = fade j * (3/4) from pow_succ _ _]
    norm_num
    linarith only [ih, Nat.cast_nonneg (α := ℝ) j]

theorem spread (j : ℕ) : eta/(size j:ℝ) * ((2 + bits j:ℕ) * (7/10:ℝ)) ≤ 49/160 * fade j ^ 2 := by
  have hs := Nat.cast_pos (α := ℝ) |>.mpr (size_pos j)
  rw [div_mul_eq_mul_div,div_le_iff₀ hs,eta]
  push_cast
  linarith only [bits_le j,fade_pay j]

theorem stretch (j : ℕ) : eta/(size j:ℝ) * ((5:ℕ) * (7/10:ℝ)) ≤ 35/1600 * fade j ^ 2 := by
  have hs := Nat.cast_pos (α := ℝ) |>.mpr (size_pos j)
  rw [div_mul_eq_mul_div,div_le_iff₀ hs,eta]
  push_cast
  linarith only [fade_pay j,Nat.cast_nonneg (α := ℝ) j]

theorem cap_start (j : ℕ) :
    (4*(bins j:ℝ)) ^ (eta/(size j:ℝ)) ≤ capUp j := by
  have hs := Nat.cast_pos (α := ℝ) |>.mpr (size_pos j)
  apply power_two_bound (mul_pos (by norm_num) (bins_rpos j)) (k := 2 + bits j)
    (by rw [bins_cast,pow_add];norm_num) (div_nonneg eta_pos.le hs.le) (by positivity)
  have hm := mul_le_mul (spread j) (show 1+45/100*fade j^2 ≤ 145/100 by linarith only [fade_sq j])
    (by positivity) (by positivity)
  linarith only [hm,sq_nonneg (fade j)]

theorem cap_block (j d : ℕ) :
    ((25:ℝ)^d)^(eta/(size j:ℝ)) ≤ 1+capCost j*work d := by
  have hs := Nat.cast_pos (α := ℝ) |>.mpr (size_pos j)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 25),
    mul_comm (d:ℝ), Real.rpow_mul_natCast (by norm_num)]
  apply Pooling.Pair.rise (by positivity) (capCost_nn _)
  · apply power_two_bound (by norm_num) (by norm_num : (25:ℝ) ≤ 2^5)
      (div_nonneg eta_pos.le hs.le) (capCost_nn _)
    unfold capCost
    have hm := mul_le_mul (stretch j) (show 1+23/1000*fade j^2 ≤ 1023/1000 by
      linarith only [fade_sq j]) (by positivity) (by positivity)
    linarith only [hm,sq_nonneg (fade j)]
  · unfold pace capCost
    linarith only [fade_sq j]


theorem span_start (j : ℕ) :
    ((size j:ℝ) * (4*bins j)) ^ eta ≤ spanUp j := by
  have hu : (size j:ℝ)*(4*bins j) ≤ 2^70*((2:ℝ)^5)^j := by
    rw [sizeR,bins_cast,← pow_mul,←pow_add,show (4:ℝ)=2^2 by norm_num,← pow_add,← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    cases j <;> simp only [bits] <;> omega
  apply le_trans (Real.rpow_le_rpow (by positivity) hu eta_pos.le)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2^5),
    mul_comm (j:ℝ), Real.rpow_mul_natCast (by positivity)]
  have ha : ((2:ℝ)^70)^eta ≤ 1+45/100 :=
    power_two_bound (by positivity) le_rfl eta_pos.le (by norm_num) (by norm_num [eta])
  have hb : ((2:ℝ)^5)^eta ≤ 1+3/100 :=
    power_two_bound (by positivity) le_rfl eta_pos.le (by norm_num) (by norm_num [eta])
  rw [show (1:ℝ)+45/100 = 145/100 by norm_num] at ha
  rw [show (1:ℝ)+3/100 = 103/100 by norm_num] at hb
  exact mul_le_mul ha (pow_le_pow_left₀ (by positivity) hb j) (by positivity) (by norm_num)

theorem span_block (d : ℕ) : ((25:ℝ)^d)^eta ≤ 1+spanCost*work d := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 25),
    mul_comm (d:ℝ), Real.rpow_mul_natCast (by norm_num)]
  exact Pooling.Pair.rise (by positivity) spanCost_p.le
    (power_two_bound (by norm_num) (by norm_num : (25:ℝ) ≤ 2^5)
      eta_pos.le spanCost_p.le (by norm_num [eta,spanCost])) (by norm_num [spanCost,pace]) d

theorem pass_start : (2:ℝ)^eta ≤ passUp := by
  rw [show passUp = 1+5/1000 by norm_num [passUp]]
  exact power_two_bound (by norm_num) (by norm_num : (2:ℝ) ≤ 2^1)
    eta_pos.le (by norm_num) (by norm_num [eta])

theorem raise (j d : ℕ) :
    (inflation j d) ^ (eta/(size j:ℝ)) ≤ capUp j*(1+capCost j*work d) := by
  rw [inflation,Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul (cap_start _) (cap_block _ _) (by positivity) (capUp_p _).le

theorem widen (j d : ℕ) :
    ((size j:ℝ)*inflation j d)^eta ≤ spanUp j*(1+spanCost*work d) := by
  rw [inflation,← mul_assoc,Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul (span_start _) (span_block _) (by positivity) (spanUp_p _).le

theorem pass (d : ℕ) :
    ((2:ℝ)*25^d)^eta ≤ passUp*(1+spanCost*work d) := by
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul pass_start (span_block _) (by positivity) passUp_p.le


end
end Sorting.Crown
