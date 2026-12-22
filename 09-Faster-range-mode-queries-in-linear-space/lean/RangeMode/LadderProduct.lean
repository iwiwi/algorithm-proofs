module

public import RangeMode.LadderPool

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

set_option exponentiation.threshold 1024
namespace Scale

theorem H_bound (a : Scale) :
    a.H.body*2^a.H.k ≤ 3*(a.e.Q*a.e.Q) ∧
    a.H.time a.rawCharge * 2^a.H.k ≤
      (2*a.rawCharge+a.e.c.cost*(a.H.k+1))*a.e.Q ∧
    a.e.Z^1024 ≤ 2^a.H.k ∧ a.H.k ≤ a.e.Z := by
  obtain ⟨_,_,_,hs,ht,hl,hu⟩ := a.e.c.summary (a.e.d+a.e.v+a.e.r) (a.e.d+a.e.v+a.e.r)
    a.rawCharge
  have hL : a.e.d+a.e.v+a.e.r ≤ a.e.L := by
    have := a.e.ample; have := a.e.small; unfold Scheme.L; omega
  rw [Nat.min_self] at hl hu
  refine ⟨Nat.le_trans hs ?_,ht,?_,Nat.le_trans hu (Nat.le_trans hL a.e.scope)⟩
  · unfold Scheme.Q; omega
  have hh : a.e.d < a.e.c.unit*(a.H.k+1) := Nat.lt_of_le_of_lt (by omega) hl
  have hx : a.e.t*1024 < a.H.k+1 := Nat.lt_of_mul_lt_mul_left (a := a.e.c.unit)
    (Nat.lt_of_le_of_lt (by rw [show a.e.c.unit*(a.e.t*1024) = 1024*a.e.c.unit*a.e.t by ac_rfl]
                            exact a.e.large) hh)
  rw [Scheme.Z,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem H_space (a : Scale) (side : Bool) : (a.plan side).slots*a.e.Z ≤ 3*a.e.N := by
  obtain ⟨hs,_,hk,_⟩ := a.H_bound
  have hh := Nat.le_trans hs (Nat.mul_le_mul_left _ a.e.square)
  change a.e.Z*(a.e.Z*(a.e.frame.num*a.H.body))*a.e.Z ≤ _
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos a.e.zp : 0 < a.e.Z^2)
  apply Nat.le_trans _ (Nat.le_trans hh (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  apply Nat.le_trans _ (Nat.mul_le_mul_left a.H.body (Nat.le_trans
    (a.e.power (by decide : 134+1+2 ≤ 1024)) hk))
  rw [Nat.pow_add a.e.Z (134+1) 2,Nat.pow_succ a.e.Z 134]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a.e.copies)))
  exact Nat.le_of_eq (by ac_rfl)

theorem Qsmall (a : Scale) : a.e.Q ≤ a.e.B*a.e.Z^3 := by
  rw [a.e.Q_eq,← a.BX,Nat.pow_succ a.e.Z 2,Nat.pow_two,← Nat.mul_assoc,← Nat.mul_assoc]
  have := Nat.le_trans a.XT a.e.tiny
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ this) this) a.e.tiny

def charge (c : Bulk.Core) := 131072+2*c.cost

theorem H_charge (a : Scale) :
    2*a.rawCharge+a.e.c.cost*(a.H.k+1) ≤ charge a.e.c*a.e.Z^2 := by
  have hz : a.e.Z ≤ a.e.Z^2 := by simpa using a.e.power (by decide : 1 ≤ 2)
  have hx : a.H.k+1 ≤ 2*a.e.Z^2 := by have := a.e.wide; have := a.H_bound.2.2.2; omega
  have hh := Nat.mul_le_mul_left a.e.c.cost hx
  rw [Nat.mul_left_comm] at hh
  rw [charge,Nat.add_mul,Nat.mul_assoc 2,rawCharge]
  have := Nat.pow_le_pow_left a.e.tiny 2
  omega

theorem H_cost (a : Scale) : a.e.frame.num*a.H.time a.rawCharge ≤ charge a.e.c*a.e.B := by
  obtain ⟨_,ht,hk,_⟩ := a.H_bound
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^a.H.k)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul a.e.classes (Nat.le_trans ht (Nat.mul_le_mul a.H_charge a.Qsmall)))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_trans
    (a.e.power (by decide : 132+2+3 ≤ 1024)) hk))
  rw [Nat.pow_add a.e.Z (132+2) 3,Nat.pow_add a.e.Z 132 2]
  exact Nat.le_of_eq (by ac_rfl)

end Scale

end RangeMode.Ladder
