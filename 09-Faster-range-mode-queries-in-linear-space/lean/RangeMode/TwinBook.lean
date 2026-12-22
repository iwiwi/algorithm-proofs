module

public import RangeMode.TwinLibrary

@[expose] public section

namespace RangeMode.Twin
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Params
set_option exponentiation.threshold 1024

theorem constant (a : Params) {i : Nat} (hi : i ≤ 1024) : a.Z^i ≤ a.W :=
  Nat.le_trans (a.power hi) (Nat.le_trans a.strong (Nat.le_trans a.BQ a.QW))

theorem selectors (a : Params) : Contour.selWords a.t ≤ a.W := by
  change 2^(2*a.t)*a.t ≤ _
  rw [Nat.mul_comm 2,Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_left _ a.tiny)
  change a.Z^2*a.Z ≤ _
  rw [← Nat.pow_succ]; exact a.constant (by decide)

theorem paths (a : Params) {z : Path} (ht : z.t = a.t) (hc : z.F*(z.q/a.t) ≤ a.W) :
    z.lc ≤ 7*a.W := by
  have h : Contour.rowWords (z.q/a.t) = 6*(z.q/a.t) := by unfold Contour.rowWords; omega
  rw [Path.lc,ht,h,Nat.mul_left_comm z.F]
  have := a.selectors
  omega

theorem fine_space (a : Params) : a.fine.lc ≤ 7*a.W := by
  apply a.paths rfl
  change a.V*(a.Q/a.t) ≤ a.Q*a.V
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)

theorem coarse_space (a : Params) : a.coarse.lc ≤ 7*a.W := by
  apply a.paths rfl
  rw [a.F,W,← a.eqQ]
  change a.V*a.t*a.w*(a.V*a.w*a.t*a.t/a.t) ≤ _
  rw [Nat.mul_div_cancel _ a.tp,Nat.pow_two a.w]
  exact Nat.le_of_eq (by ac_rfl)

theorem layer_space (a : Params) : a.layer.words ≤ 39*a.W := by
  have hq : a.coarse.q ≤ a.Q :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ a.wp) (Nat.le_of_eq a.qu)
  have h := Nat.le_trans (Nat.mul_le_mul_right a.B hq) (Nat.le_trans (Nat.le_of_eq a.QB) a.NW)
  have := a.coarse_space
  change a.coarse.lc+a.coarse.q*(32*a.B) ≤ _
  rw [Nat.mul_left_comm a.coarse.q]; omega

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

theorem space (a : Params) (A : List Nat) : a.board.words A ≤ 17*A.length+149*a.W := by
  have ha : a.d ≤ a.W := Nat.le_trans a.dq a.QW
  have := a.layer_space; have := a.fine_space; have := a.common_space A
  have := a.header_size; have := a.dp; have := a.pages_le
  have ht : 2^a.t*a.t ≤ a.W := Nat.le_trans (Nat.mul_le_mul_left a.Z a.tiny)
    (by rw [← Nat.pow_two]; exact a.constant (by decide))
  let n := A.length
  change n+(n+(n+(n+n)))+(a.common.p.d+
    (Four.words n a.pages a.t+(a.fine.lc+(a.layer.words+a.common.words A))))+a.board.header ≤ _
  rw [a.eq_d,Four.words_eq]; omega

end Params

end RangeMode.Twin
