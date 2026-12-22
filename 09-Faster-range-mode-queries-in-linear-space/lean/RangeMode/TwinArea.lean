module

public import RangeMode.TwinSpeed

@[expose] public section

namespace RangeMode.Twin
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

set_option exponentiation.threshold 1024
namespace Params

theorem mult (a : Params) : a.t*(a.w^2*a.t) ≤ a.Z^4 := by
  rw [show a.Z^4=a.Z*a.Z^3 from Nat.pow_succ',Nat.pow_succ a.Z 2]
  exact Nat.mul_le_mul a.tiny (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_trans a.wt a.tiny) _) a.tiny)

theorem Garea (a : Params) {k : Nat} (hk : k ≤ 60) : a.G*a.Q*a.Z^k ≤ a.W := by
  have hm : 0 < a.M := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [show a.G*a.Q*a.Z^k*a.M = a.G*a.M*a.Q*a.Z^k by ac_rfl,
    a.GQ,a.area,Nat.mul_assoc,a.M_eq]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul_right _ a.mult)
  rw [← Nat.pow_add]; exact a.power (by omega)

theorem gq (a : Params) : a.G*a.Q ≤ a.W := by
  simpa using a.Garea (by decide : 0 ≤ 60)

theorem H_space (a : Params) : Dense.area a.core ≤ 3*a.W := by
  obtain ⟨hs,_,hk,_⟩ := a.H_bound
  have hn := Nat.le_trans hs (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_eq a.area)
    (Nat.mul_le_mul_left a.W (a.mult))))
  change Dense.classes a.core*(a.groups*a.H.body) ≤ _
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos a.zp : 0 < a.Z^4)
  rw [Nat.mul_assoc 3]
  apply Nat.le_trans _ hn
  apply Nat.le_trans _ (Nat.mul_le_mul_left a.H.body (Nat.le_trans
    (a.power (by decide : 322+4 ≤ 1024)) hk))
  rw [Nat.pow_add a.Z 322 4]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a.copies))
  exact Nat.le_of_eq (by ac_rfl)

theorem dense_space (a : Params) : Dense.words a.core ≤ 6*a.W := by
  have hh : a.G*a.d ≤ a.W := Nat.le_trans (Nat.mul_le_mul_left _ a.dq) a.gq
  have ht : a.Z*(a.G*a.d) ≤ a.W := by
    rw [Nat.mul_comm]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a.dq))
    simpa using a.Garea (by decide : 1 ≤ 60)
  have := a.H_space
  change a.G*a.sim.D + (a.Z*(a.G*a.sim.D)+a.Z*(a.G*a.sim.D))+Dense.area a.core ≤ _
  rw [a.dim]; omega

end Params

end RangeMode.Twin
