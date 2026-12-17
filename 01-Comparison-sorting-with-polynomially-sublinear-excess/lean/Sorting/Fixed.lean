module

public import Sorting.Dilate

@[expose] public section
set_option exponentiation.threshold 5000

/-!
# One explicit choice of the absolute constants
-/

namespace Sorting.Fixed
noncomputable section
open Stock

def rate : ℝ := 1/10^351
def theta : ℝ := 15/10^384

theorem rp : 0 < rate := by unfold rate;positivity
theorem tp : 0 < theta := by unfold theta;positivity
theorem rs : rate ≤ 1/1000 := by norm_num [rate]
theorem ts : theta ≤ 1/24 := by norm_num [theta]
theorem tiny : theta*Tourney.H ≤ 1 := by norm_num [theta,Tourney.H]
theorem tr : theta ≤ 15*rate/10^33 := by norm_num [rate,theta]
theorem base_lb : 2/10^26 ≤ base := by
  norm_num [base,first,second,third,fourth,Tourney.credit]
theorem second_eq : second = 8/10^13 := by norm_num [second,third,fourth]
theorem third_eq : third = 4/10^8 := by norm_num [third,fourth]
theorem src_bound (dir : Bool) : 8/10^13 ≤ src dir ∧ src dir ≤ 4/10^8 := by
  rw [← second_eq,← third_eq]
  cases dir
  · exact ⟨c23,le_rfl⟩
  · exact ⟨le_rfl,c23⟩

def params : Params where
  rate := rate
  gain := gain
  p := 40
  minLength := 1000
  rate_pos := rp
  rate_lt := lt_of_le_of_lt rs (by norm_num)
  gain_pos := gain_p
  length_pos := by norm_num

/-- Choose the dyadic scale separately at each value of the allowance. -/
theorem dyadic {b : ℝ} (hp : 0 < b) (hs : b ≤ 1) :
    ∃ d : ℕ, 0 < d ∧ 1 ≤ b*(↑((2:ℕ)^d):ℝ)^13 ∧
      b*(↑((2:ℕ)^d):ℝ)^13 ≤ 10000 := by
  have h : 1 ≤ 1/b := (one_le_div hp).mpr hs
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near h (show 1 < (2:ℝ)^13 by norm_num)
  rw [le_div_iff₀ hp] at hj
  rw [div_lt_iff₀ hp] at hj'
  refine ⟨j+1,Nat.succ_pos _,?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm (j+1) 13,pow_mul]
  constructor
  · rw [mul_comm];exact hj'.le
  · rw [pow_succ]
    linarith only [hj]

end
end Sorting.Fixed
