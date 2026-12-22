module

public import RangeMode.BandSize

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

set_option exponentiation.threshold 1024
namespace Params

theorem room (a : Params) : a.q+1 ≤ a.B := by
  have := a.ample; have := a.tp; have h : a.q+a.b ≤ a.Z := a.scope
  have h' : a.Z ≤ a.B := Nat.le_trans (by simpa using a.power (by decide : 1 ≤ 1024)) a.strong
  omega

theorem H_bound (a : Params) :
    a.H.body*2^a.H.k ≤ 3*(a.Q*a.Q) ∧
    a.H.time Dense.charge * 2^a.H.k ≤
      (16384+a.c.cost*(a.H.k+1))*a.d ∧
    a.Z^1024 ≤ 2^a.H.k ∧ a.H.k ≤ a.Z := by
  obtain ⟨_,_,_,hs,ht,hl,hu⟩ := a.c.summary (a.q) (a.b+a.r+(a.v+2*a.r))
    Dense.charge
  have hL : a.q ≤ a.L := by
    unfold L; omega
  rw [a.d_eq] at hs ht
  refine ⟨Nat.le_trans hs ?_,ht,?_,Nat.le_trans hu (Nat.le_trans (Nat.min_le_left _ _)
    (Nat.le_trans hL a.scope))⟩
  · have := Nat.mul_le_mul_left a.Q a.dq
    unfold Q at *; omega
  have := a.ord
  have hh : a.b < a.c.unit*(a.H.k+1) := Nat.lt_of_le_of_lt (by omega) hl
  have hx : a.t*1024 < a.H.k+1 := Nat.lt_of_mul_lt_mul_left (a := a.c.unit)
    (Nat.lt_of_le_of_lt (by rw [show a.c.unit*(a.t*1024) = 1024*a.c.unit*a.t by ac_rfl]
                            exact a.inner) hh)
  rw [Z,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem classes (a : Params) : Dense.classes a.core ≤ a.Z^130 := by
  change a.Z*4*(2*a.M)*(2*a.M) ≤ _
  rw [show a.Z*4*(2*a.M)*(2*a.M) = 16*(a.Z*a.M*a.M) by
    rw [show 16=4*2*2 by decide]; ac_rfl]
  apply Nat.le_trans (Nat.mul_le_mul_right _ a.wide)
  rw [a.M_eq]
  rw [← Nat.pow_succ',← Nat.pow_add,← Nat.pow_succ']; exact Nat.le_refl _

theorem copies (a : Params) : Dense.classes a.core*a.groups ≤ a.Z^322 := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ a.classes)
  rw [groups,a.M_eq]
  rw [← Nat.pow_mul,← Nat.pow_add]; exact Nat.le_refl _

theorem small (a : Params) : a.d ≤ a.B*a.Z^4 := by
  rw [d,Nat.pow_succ a.Z 3,Nat.mul_comm (a.Z^3),← Nat.mul_assoc a.B,Nat.pow_succ' (n:=2)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ a.tiny) (Nat.mul_le_mul (Nat.le_trans a.wt a.tiny) (Nat.pow_le_pow_left a.tiny _))

theorem chunk (a : Params) : Dense.classes a.core*a.E ≤ a.B := by
  have hp : 0 < a.groups := Nat.pow_pos (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [Nat.mul_assoc,Nat.mul_comm a.E,a.partition]
  apply Nat.le_trans (Nat.mul_le_mul a.classes a.small)
  rw [Nat.mul_left_comm,← Nat.pow_add]
  rw [groups,a.M_eq]
  rw [← Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (a.power (by decide))

end Params

end RangeMode.Band
