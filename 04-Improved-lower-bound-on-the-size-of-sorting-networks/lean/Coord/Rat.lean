module

-- Adapted from SplinePotential, SortForge (MIT, copyright 2026 totomanov).
-- Pinned provenance and license in THIRD_PARTY.md.
@[expose] public section

namespace SplinePotential
theorem rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have := Rat.mul_le_mul_of_nonneg_left hb ha
  simpa using this

theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact rat_mul_nonneg h h
  · have hn : 0 ≤ -a := by grind
    have := rat_mul_nonneg hn hn
    grind

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hinv : 0 ≤ b⁻¹ := by
    by_cases h : 0 ≤ b⁻¹
    · exact h
    · have hlt : b⁻¹ < 0 := by grind
      have hmul : b * b⁻¹ < b * 0 := Rat.mul_lt_mul_of_pos_left hlt hb
      have h1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
      grind
  rw [Rat.div_def]
  exact rat_mul_nonneg ha hinv

theorem rat_mul_right_cancel {a b c : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 := congrArg (· * c⁻¹) h
  have hc1 : c * c⁻¹ = 1 := Rat.mul_inv_cancel c hc
  grind

end SplinePotential
