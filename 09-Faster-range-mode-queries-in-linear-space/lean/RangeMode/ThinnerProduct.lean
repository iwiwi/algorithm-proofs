module

public import RangeMode.ThinnerPlan

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

set_option exponentiation.threshold 1024

namespace Params

theorem room (a : Params) : a.e.d+a.e.r+1 ≤ a.B := by
  have := a.e.ample; have := a.e.small
  have h : a.e.L ≤ a.e.Z := a.e.scope
  have h' : a.e.Z ≤ a.B := Nat.le_trans (by simpa using a.e.power (by decide : 1 ≤ 512)) a.strong
  unfold Scheme.L at h
  omega

theorem H_bound (a : Params) :
    a.H.body*2^a.H.k ≤ 3*(a.Q*a.Q) ∧
    a.H.time Dense.charge * 2^a.H.k ≤
      (16384+a.e.c.cost*(a.H.k+1))*a.d ∧
    a.e.Z^1024 ≤ 2^a.H.k ∧ a.H.k ≤ a.e.Z := by
  obtain ⟨_,_,_,hs,ht,hl,hu⟩ := a.e.c.summary (a.e.d+a.e.r+a.e.r) (a.a+3+a.e.r)
    Dense.charge
  have hL : a.e.d+a.e.r+a.e.r ≤ a.e.L := by
    have := a.e.ample; have := a.e.small; unfold Scheme.L; omega
  rw [a.d_eq] at hs ht
  refine ⟨Nat.le_trans hs ?_,ht,?_,Nat.le_trans hu (Nat.le_trans (Nat.min_le_left _ _)
    (Nat.le_trans hL a.e.scope))⟩
  · have := Nat.mul_le_mul_left a.Q a.dq
    unfold Q at *; omega
  have := a.order
  have hh : a.a < a.e.c.unit*(a.H.k+1) := Nat.lt_of_le_of_lt (by omega) hl
  have hx : a.e.t*1024 < a.H.k+1 := Nat.lt_of_mul_lt_mul_left (a := a.e.c.unit)
    (Nat.lt_of_le_of_lt (by rw [show a.e.c.unit*(a.e.t*1024) = 1024*a.e.c.unit*a.e.t by ac_rfl]
                            exact a.inner) hh)
  rw [Scheme.Z,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem classes (a : Params) : Dense.classes a.core ≤ a.e.Z^130 := by
  change a.e.Z*4*(2*a.e.M)*(2*a.e.M) ≤ _
  rw [show a.e.Z*4*(2*a.e.M)*(2*a.e.M) = 16*(a.e.Z*a.e.M*a.e.M) by
    rw [show 16=4*2*2 by decide]; ac_rfl]
  apply Nat.le_trans (Nat.mul_le_mul_right _ a.e.wide)
  rw [a.e.M_eq]
  rw [← Nat.pow_succ',← Nat.pow_add,← Nat.pow_succ']; exact Nat.le_refl _

theorem copies (a : Params) : Dense.classes a.core*a.groups ≤ a.e.Z^322 := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ a.classes)
  rw [groups,a.e.M_eq]
  rw [← Nat.pow_mul,← Nat.pow_add]; exact Nat.le_refl _

theorem small (a : Params) : a.d ≤ a.B*a.e.Z^3 := by
  rw [d,← a.Bt,Nat.pow_succ a.e.Z 2,Nat.pow_two,Nat.mul_comm 8,
    ← Nat.mul_assoc a.B,← Nat.mul_assoc a.B]
  have := a.e.wide
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ a.e.tiny) a.e.tiny) (by omega)

theorem chunk (a : Params) : Dense.classes a.core*a.E ≤ a.B := by
  have hp : 0 < a.groups := Nat.pow_pos (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [Nat.mul_assoc,Nat.mul_comm a.E,a.partition]
  apply Nat.le_trans (Nat.mul_le_mul a.classes a.small)
  rw [Nat.mul_left_comm,← Nat.pow_add]
  rw [groups,a.e.M_eq]
  rw [← Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (a.e.power (by decide))

end Params

end RangeMode.Thinner
