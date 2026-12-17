module

public import Sorting.Pooling.CRate

@[expose] public section

/-!
# A summable reserve for high tournament ranks
-/

namespace Sorting.Crown
open Tourney
open Finset

noncomputable section

def cWeight (j : ℕ) := 200 * (size j : ℝ) * (1-9/10*fade j)
def wWeight (j : ℕ) : ℝ := (5/4)^j
def budget (j : ℕ) (U V : ℝ) := cWeight j*U+wWeight j*V
def ordinary (j : ℕ) (U V : ℝ) :=
  2*cWeight j*U*capUp j + wWeight j * (2*U*spanUp j + V*passUp)
def spike (j : ℕ) (U V : ℝ) :=
  2*cWeight j*U*capUp j*capCost j + wWeight j * (2*U*spanUp j + V*passUp)*spanCost

theorem cWeight_p (j : ℕ) : 0 < cWeight j :=
  mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (size_pos _))) (by linarith only [fade_le j])
theorem wWeight_p (j : ℕ) : 0 < wWeight j := by unfold wWeight;positivity

variable {j : ℕ} {U V x : ℝ}

theorem spike_nn (hu : 0 ≤ U) (hv : 0 ≤ V) : 0 ≤ spike j U V := by
  have := cWeight_p j
  have := wWeight_p j
  have := capUp_p j
  have := capCost_nn j
  have := spanUp_p j
  have := spanCost_p
  have := passUp_p
  unfold spike
  positivity

theorem rise_le (j : ℕ) : wWeight j * spanUp j ≤ 145/100*((size j:ℝ)*fade j) := by
  rw [wWeight, spanUp, sizeR,fade, mul_left_comm ((5/4:ℝ)^j),← mul_pow,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)

theorem charged_le (j : ℕ) :
    capUp j*(1+9*capCost j) ≤ 1+751/1000*fade j^2 := by
  unfold capUp capCost
  linarith only [mul_le_mul_of_nonneg_left (fade_sq j) (sq_nonneg (fade j)),sq_nonneg (fade j)]

theorem fade_gain (hx : 0 ≤ x) :
    400*(1-9/10*x)*(1+751/1000*x^2) + 2*(145/100)*x*(1+9*spanCost) ≤
      400*(1-9/10*(x*(3/4))) := by
  unfold spanCost
  linarith only [mul_nonneg hx (sq_nonneg (9*x-5)),hx]

theorem sum_le (j : ℕ) :
    2*cWeight j*capUp j*(1+9*capCost j) + 2*(wWeight j*spanUp j)*(1+9*spanCost) ≤
      cWeight (j+1) := by
  have h₁ := mul_le_mul_of_nonneg_left (charged_le j) (cWeight_p j).le
  have h₂ := mul_le_mul_of_nonneg_right (rise_le j)
    (show 0 ≤ 1+9*spanCost by norm_num [spanCost])
  have h₃ := mul_le_mul_of_nonneg_left (fade_gain (fade_p j).le)
    (Nat.cast_nonneg (α := ℝ) (size j))
  unfold cWeight at h₁ ⊢
  rw [size_succ,Nat.cast_mul,Nat.cast_ofNat,show fade (j+1) = fade j*(3/4) from pow_succ _ _]
  linarith only [h₁,h₂,h₃]

theorem pass_le (j : ℕ) :
    wWeight j*passUp*(1+9*spanCost) ≤ wWeight (j+1) := by
  rw [show wWeight (j+1) = wWeight j*(5/4) from pow_succ _ _,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by norm_num [passUp,spanCost]) (wWeight_p j).le

theorem amortize (j : ℕ) (hu : 0 ≤ U) (hv : 0 ≤ V) :
    ordinary j U V + 9*spike j U V ≤ budget (j+1) U V := by
  unfold budget ordinary spike
  linarith only [mul_le_mul_of_nonneg_right (sum_le j) hu,
    mul_le_mul_of_nonneg_right (pass_le j) hv]

theorem first_le (j : ℕ) : budget j (capUp j) (spanUp j) ≤ 300*(size j : ℝ) := by
  have h₁ : cWeight j ≤ 200*(size j:ℝ) :=
    mul_le_of_le_one_right (by positivity) (sub_le_self _ (by have := fade_p j;positivity))
  have h₂ : capUp j ≤ 145/100 := by unfold capUp;linarith only [fade_sq j]
  have h₃ := mul_le_mul h₁ h₂ (capUp_p _).le (by positivity)
  unfold budget
  linarith only [h₃,rise_le j,mul_le_mul_of_nonneg_left (fade_le j)
    (Nat.cast_nonneg (α := ℝ) (size j)),Nat.cast_nonneg (α := ℝ) (size j)]

end
end Sorting.Crown
