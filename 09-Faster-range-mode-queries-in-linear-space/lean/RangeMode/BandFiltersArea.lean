module

public import RangeMode.BandLibrary

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Params
set_option exponentiation.threshold 1024

theorem scale_le (a : Params) {i : Nat} (hi : i ≤ a.u) : 2^i ≤ a.t :=
  by rw [a.eq]; exact Nat.pow_le_pow_right (by decide) (Nat.le_trans hi a.ur)

theorem compact (a : Params) {i : Nat} (hi : i ≤ a.u) :
    a.cuts i*2*(33*(2^(2*(2*i))*a.B))*2^i ≤ 66*a.W := by
  have hh : 2^(2*(2*i))*2^i ≤ a.stride i := by
    have := a.distance
    rw [← Nat.pow_add,stride]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hv := Nat.mul_le_mul_right a.B (Nat.mul_le_mul_left (a.cuts i) hh)
  rw [a.cut_eq hi,a.QB] at hv
  apply Nat.le_trans _ (Nat.mul_le_mul_left 66 (Nat.le_trans hv a.NW))
  rw [show (66:Nat)=2*33 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem records (a : Params) :
    a.screen.delay*a.zone.types*a.G*(2*(a.B*a.Z^31))*a.t ≤ 2*a.W := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left 2 (a.scaled (by decide : 51 ≤ 59)))
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul a.delay_le a.patterns))
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ a.BQ))))
  rw [show (51:Nat)=1+19+31 by decide,Nat.pow_add a.Z (1+19) 31,
    Nat.pow_add a.Z 1 19,Nat.pow_one]
  exact Nat.le_of_eq (by ac_rfl)

theorem area_one (a : Params) {i : Nat} (hi : i < a.u) :
    (a.strip i hi).cat.words*2^i ≤ 74*a.W := by
  have hl := Nat.le_of_lt hi
  have hb := a.scale_le hl
  have h₁ : a.Q*a.G*2^i ≤ a.W := by
    rw [Nat.mul_comm a.Q]; exact Nat.le_trans (Nat.mul_le_mul_left _ hb) a.scaled0
  have h₂ : a.B*2^i ≤ a.W := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ hb)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ a.gp)) a.menu
  have h₃ := Nat.le_trans (Nat.mul_le_mul_left _ hb) a.records
  have h₄ := a.compact hl
  apply Nat.le_trans (Nat.mul_le_mul_right _ (a.strip i hi).cat.size)
  change (a.common.Q*a.G*4+2*a.B+a.screen.delay*a.zone.types*a.G*(2*(a.B*a.bins.Z^31))+
     a.cuts i*2*(33*(2^(2*(2*i))*a.B)))*2^i ≤ _
  rw [a.binsZ,a.eq_q,Nat.add_mul,Nat.add_mul,Nat.add_mul,
    Nat.mul_right_comm _ 4,Nat.mul_assoc 2]; omega

end Params

end RangeMode.Band
