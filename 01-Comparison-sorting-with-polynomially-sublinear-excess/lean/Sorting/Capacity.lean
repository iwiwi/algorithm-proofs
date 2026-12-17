module

public import Sorting.Precision

@[expose] public section
set_option exponentiation.threshold 5000

/-!
# Rounding the capacity to an integer
-/

namespace Sorting.Fixed.Region
noncomputable section
open Stock

variable {x b B : ℝ} {D N : ℕ}

theorem population (h : Region x b B) {p : ℕ} (hz : 6 ≤ p) (hn : 1/b^p ≤ (N:ℝ)) :
    x^72 ≤ (N:ℝ) := by
  have hh : x^12 ≤ 1/b := by
    rw [le_div_iff₀ h.hp,mul_comm]
    exact (h.scale (by decide)).trans (by norm_num)
  rw [← one_div_pow] at hn
  have he := pow_le_pow_left₀ (pow_nonneg h.pos.le _) hh 6
  rw [← pow_mul] at he
  exact he.trans ((pow_le_pow_right₀ ((one_le_div h.hp).mpr
    (h.bh.trans (by norm_num))) hz).trans hn)

theorem reserve (h : Region x b B) {p : ℕ} (hz : 6 ≤ p) (hn : 1/b^p ≤ (N:ℝ)) :
    x^37 ≤ N*base/(100000*x^13)^2 := by
  have hh : 10^39 ≤ x^9 := by
    have he := pow_le_pow_left₀ (by norm_num) h.big 2
    rw [← pow_mul] at he
    exact (le_trans (by norm_num) he).trans (pow_le_pow_right₀ h.one (by decide))
  have hv : 10^10 ≤ x^9*base := by
    apply le_trans _ (mul_le_mul hh base_lb (by norm_num) (pow_nonneg h.pos.le _))
    norm_num
  rw [le_div_iff₀ (by have := h.pos;positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.population hz hn) base_p.le)
  linarith only [mul_le_mul_of_nonneg_left hv (pow_nonneg h.pos.le 63)]

theorem capacity (h : Region (D:ℝ) b B) {p : ℕ} (hz : 6 ≤ p) (hn : 1/b^p ≤ (N:ℝ)) :
    ∃ C : ℕ, D^37 ≤ C ∧
      (N:ℝ)*base ≤ 2*(100000*(D:ℝ)^13)^2*C ∧ (100000*(D:ℝ)^13)^2*C ≤ N*base := by
  let a := N*base/(100000*(D:ℝ)^13)^2
  let C := ⌊a⌋₊
  have hh := h.reserve hz hn
  have hp : 0 < (100000*(D:ℝ)^13)^2 := by have := h.pos;positivity
  have hn' := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) base_p.le
  have hl : (C:ℝ) ≤ a := Nat.floor_le (div_nonneg hn' hp.le)
  have hu : a < (C:ℝ)+1 := Nat.lt_floor_add_one a
  have hm : D^37 ≤ C := Nat.le_floor (by rw [Nat.cast_pow];exact hh)
  have hc : (1:ℝ) ≤ C :=
    (one_le_pow₀ (n := 37) h.one).trans (by exact_mod_cast hm)
  refine ⟨C,hm,?_,?_⟩
  · have he : (N:ℝ)*base/(100000*(D:ℝ)^13)^2 ≤ 2*C := hu.le.trans (by linarith only [hc])
    linarith only [(div_le_iff₀ hp).mp he]
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp hl

theorem top_small (h : Region (D:ℝ) b B) {p : ℕ} (hz : 6 ≤ p) (hn : 1/b^p ≤ (N:ℝ)) :
    2*D^3 ≤ N := by
  have hh : 2*(D:ℝ)^3 ≤ N := by
    linarith only [h.population hz hn,h.gap (i := 3) (j := 72) (by decide),pow_nonneg h.pos.le 3]
  exact_mod_cast hh

end
end Sorting.Fixed.Region
