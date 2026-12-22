module

public import RangeMode.SweepExtra

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Params

theorem patterns (a : Params) : a.zone.types ≤ a.Z^19 := by
  have ht : 2 ≤ a.t := by have := a.slack; omega
  have hp : a.t^16+1 ≤ a.t^17 := by
    have h₁ := Nat.pow_pos a.tp (n := 16)
    have h₂ := Nat.mul_le_mul_left (a.t^16) ht
    rw [Nat.pow_succ a.t 16]; omega
  have hh := Nat.pow_le_pow_left (Nat.mul_le_mul hp (Nat.pow_le_pow_left a.wt 2)) a.w
  apply Nat.le_trans hh
  rw [← Nat.pow_add,← Nat.pow_mul,a.eq,← Nat.pow_mul]
  have hx : a.r*((17+2)*a.w) ≤ a.t*19 := by
    rw [Nat.mul_left_comm,Nat.mul_comm a.t]
    exact Nat.mul_le_mul_left _ a.capacity
  unfold Z
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) hx

theorem sample_rows (a : Params) : a.screen.delay*(a.G*(a.zone.types*(32*a.B))) ≤ 32*a.W := by
  have hl : a.screen.delay ≤ a.Z := Nat.le_trans (eight a.big) (Nat.le_trans (Nat.le_of_eq a.eq.symm) a.tiny)
  apply Nat.le_trans (Nat.mul_le_mul hl (Nat.mul_le_mul_left _ (Nat.mul_le_mul a.patterns
    (Nat.mul_le_mul_left 32 a.BQ))))
  apply Nat.le_trans _ (Nat.mul_le_mul_left 32 (a.Garea (by decide : 20 ≤ 60)))
  rw [Nat.pow_succ a.Z 19]; exact Nat.le_of_eq (by ac_rfl)

theorem sample_cols (a : Params) : a.screen.delay*(a.G*(32*a.B)) ≤ 32*a.W := by
  have hl : a.screen.delay ≤ a.Z := Nat.le_trans (eight a.big) (Nat.le_trans (Nat.le_of_eq a.eq.symm) a.tiny)
  apply Nat.le_trans (Nat.mul_le_mul hl (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 32 a.BQ)))
  apply Nat.le_trans _ (Nat.mul_le_mul_left 32 (a.Garea (by decide : 1 ≤ 60)))
  rw [Nat.pow_one]; exact Nat.le_of_eq (by ac_rfl)

theorem library (a : Params) : a.screen.lists ≤ 65*a.W := by
  have := Nat.le_trans (Nat.mul_le_mul_left a.G a.g_le) a.gq
  have := a.sample_rows; have := a.sample_cols
  change a.G*a.G+a.screen.delay*(a.G*(32*a.B)+a.G*(a.zone.types*(32*a.B))) ≤ _
  rw [Nat.mul_add]; omega

theorem common_space (a : Params) (A : List Nat) : a.common.words A ≤ 79*a.W := by
  have hs := Screen.words_le (s := a.screen) a.common.dq
  change a.screen.words ≤ a.G*a.common.Q*a.Z^25 at hs
  rw [a.eq_q] at hs
  have := Nat.le_trans hs (a.Garea (by decide))
  have := Nat.le_trans (Nat.mul_le_mul_left a.G a.BQ) a.gq
  have := a.dense_space; have := a.extra_space (a.common.P A); have := a.library
  change a.G*a.B+(a.screen.words+a.screen.lists)+(Dense.words a.core+a.screen.extra (a.common.P A)) ≤ _
  omega

end Params

end RangeMode.Sweep
