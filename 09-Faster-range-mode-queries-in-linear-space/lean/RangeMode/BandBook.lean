module

public import RangeMode.BandVolume

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Params
set_option exponentiation.threshold 1024

theorem header_size (a : Params) : a.board.header ≤ a.W := by
  have hl : a.L+1 ≤ 2*a.Z := by
    have := a.wide
    have hh : a.L ≤ a.Z := a.scope
    omega
  change 4096*(a.L+1)^3 ≤ _
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 3))
  rw [Nat.mul_pow,← Nat.mul_assoc]
  apply Nat.le_trans _ (a.constant (by decide : 4+3 ≤ 1024))
  rw [Nat.pow_add a.Z 4 3]
  apply Nat.mul_le_mul_right
  exact Nat.le_trans (by decide : 4096*2^3 ≤ 16^4) (Nat.pow_le_pow_left a.wide _)

theorem space (a : Params) (A : List Nat) : a.board.words A ≤ 17*A.length+1450*a.W := by
  have ha : a.d ≤ a.W := Nat.le_trans a.dq a.QW
  have := a.stack_space A; have := a.fine_space
  have := a.header_size; have := a.dp; have := a.pages_le
  have ht : 2^a.t*a.t ≤ a.W := Nat.le_trans (Nat.mul_le_mul_left a.Z a.tiny)
    (by rw [← Nat.pow_two]; exact a.constant (by decide))
  let n := A.length
  change n+(n+(n+(n+n)))+(a.common.p.d+
    (Four.words n a.pages a.t+(a.fine.lc+a.stack.volume A)))+a.board.header ≤ _
  rw [a.eq_d,Four.words_eq]; omega

end Params

end RangeMode.Band
