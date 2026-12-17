module

public import Sorting.Pooling.CWindow
public import Sorting.Pooling.CMixture

@[expose] public section

/-!
# A summable error bound with shorter bins
-/

namespace Sorting.Crown
open Tourney
open Finset

noncomputable section

def decay (r : ℕ) : ℝ := (3/4)^r
def err (r : ℕ) := (min r 22:ℕ)/10^6 + (1-decay (r-22))/10^5

variable {n r j k : ℕ} {a L : ℝ} {F : ℝ → ℝ}

theorem decay_p (r : ℕ) : 0 < decay r := by unfold decay;positivity
theorem decay_one (r : ℕ) : decay r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem decay_succ (r : ℕ) : decay (r+1) = decay r * (3/4) := pow_succ _ _
theorem decay_mono (h : j ≤ r) : decay r ≤ decay j :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
theorem decay_size (r : ℕ) : 1/(size r:ℝ) ≤ decay r := by
  rw [sizeR,← one_div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
theorem decay_half (r : ℕ) : 1/(size (r/2):ℝ) ≤ 2*decay r := by
  have he := decay_mono (show r ≤ 2*(r/2)+1 by omega)
  rw [decay_succ,decay,pow_mul] at he
  rw [sizeR,← one_div_pow]
  have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 ≤ (3/4)^2) (r/2)
  linarith only [he,ha,decay_p r]


theorem err_nn (r : ℕ) : 0 ≤ err r :=
  add_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr (decay_one _)) (by norm_num))

theorem err_mono (h : j ≤ r) : err j ≤ err r := by
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (min_le_min h (le_refl 22))
  have h₂ := decay_mono (Nat.sub_le_sub_right h 22)
  unfold err
  linarith only [h₁,h₂]

theorem err_up (r : ℕ) : err r ≤ 32/10^6 := by
  unfold err
  have h := Nat.cast_le (α := ℝ) |>.mpr (min_le_right r 22)
  rw [Nat.cast_ofNat] at h
  linarith only [h,decay_p (r-22)]

theorem err_early (hj : j < 22) : err j + 6*edgeLoss 1 ≤ err (j+1) := by
  rw [err,err,min_eq_left hj.le,min_eq_left hj,Nat.sub_eq_zero_of_le hj.le,
    Nat.sub_eq_zero_of_le hj,Nat.cast_succ,loss_eq]
  linarith only

theorem inv_tail (s r : ℕ) (hr : 21+s/2 ≤ r) :
    1/(size r:ℝ) ≤ 2*decay s / 2^21 := by
  have hh := one_div_le_one_div_of_le (Nat.cast_pos (α := ℝ) |>.mpr (size_pos _))
    (Nat.cast_le.mpr (size_mono hr))
  apply hh.trans
  rw [show size (21+s/2) = size 21 * size (s/2) from pow_add _ _ _,
    Nat.cast_mul,sizeR 21,mul_comm,← div_div]
  exact div_le_div_of_nonneg_right (decay_half s) (by norm_num)

theorem err_late (s : ℕ) :
    err (22+s) + 6*edgeLoss (2+s/2) + 1/(size (23+s-(2+s/2)):ℝ) ≤ err (22+s+1) := by
  have hh := inv_tail s (23+s-(2+s/2)) (by omega)
  have he : edgeLoss (2+s/2) ≤ 2*decay s/2^24 := by
    rw [loss_eq,show 22+(2+s/2) = s/2+24 by omega,pow_add,← div_div,← sizeR]
    exact div_le_div_of_nonneg_right (decay_half s) (by norm_num)
  rw [err,err,min_eq_right (by omega : 22 ≤ 22+s),min_eq_right (by omega : 22 ≤ 22+s+1),
    show 22+s-22 = s by omega,show 22+s+1-22 = s+1 by omega,decay_succ]
  linarith only [hh,he,decay_p s]

end
end Sorting.Crown
