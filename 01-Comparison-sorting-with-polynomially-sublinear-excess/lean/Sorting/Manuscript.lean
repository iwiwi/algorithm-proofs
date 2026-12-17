module

public import Sorting.Extension

@[expose] public section

/-!
# The exponent in the original manuscript

This file checks the numerical implications for the main theorem and the
insertion corollary. Several intermediate arguments in the formalization
are different from those of the initial manuscript.
-/

namespace ComparisonSorting.Manuscript
universe u
noncomputable section

def exponent : ℝ := 1 / (2:ℝ)^(2*10^20 : ℕ) / 100

theorem bounds : 0 < exponent ∧ exponent ≤ Sorting.Fixed.delta := by
  refine ⟨by unfold exponent; positivity, ?_⟩
  have h : (10:ℝ)^36 ≤ 2^(2*10^20 : ℕ) := by
    apply le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10)
      (by norm_num : (10:ℝ) ≤ 2^4) 36)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 100)).trans
    (one_div_le_one_div_of_le (by positivity) h)

theorem weaker (m : ℕ) :
    (m:ℝ)^(1-Sorting.Fixed.delta) ≤ (m:ℝ)^(1-exponent) := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · have hl := Sorting.Fixed.delta_lt
    rw [Nat.cast_zero,Real.zero_rpow (sub_pos.mpr hl).ne',
      Real.zero_rpow (sub_pos.mpr (bounds.2.trans_lt hl)).ne']
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm)
    (sub_le_sub_left bounds.2 _)

theorem main (n : ℕ) :
    ∃ t : Tree n, Sorts.{u} t ∧
      (t.height:ℝ) ≤ Real.logb 2 (n.factorial:ℝ) + (n:ℝ)^(1-exponent) := by
  obtain ⟨t,ht,hb⟩ := all_n.{u} n
  exact ⟨t,ht,hb.trans (add_le_add le_rfl (weaker n))⟩

theorem corollary {n : ℕ} (s : Finset (Fin n)) (prior : Fin n → Fin n → Prop) :
    ∃ t : Tree n, Completes.{u} t s prior ∧
      (t.height:ℝ) ≤ Real.logb 2 ((n.factorial:ℝ)/s.card.factorial) +
        4/3 * ((n-s.card:ℕ):ℝ)^(1-exponent) := by
  obtain ⟨t,ht,hb⟩ := insertion_one.{u} s prior
  exact ⟨t,ht,hb.trans (add_le_add le_rfl
    ((weaker _).trans (le_mul_of_one_le_left (by positivity) (by norm_num))))⟩

end
end ComparisonSorting.Manuscript
