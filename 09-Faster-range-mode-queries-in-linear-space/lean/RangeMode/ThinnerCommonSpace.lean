module

public import RangeMode.ThinnerSpeed

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

set_option exponentiation.threshold 1024
namespace Params

theorem Garea (a : Params) {k : Nat} (hk : k ≤ 61) : a.G*a.Q*a.e.Z^k ≤ a.e.N := by
  have hm : 0 < a.e.M := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [show a.G*a.Q*a.e.Z^k*a.e.M = a.G*a.e.M*a.Q*a.e.Z^k by ac_rfl,
    a.GQ,a.area,Nat.mul_assoc,a.e.M_eq]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left a.e.tiny 3))
  rw [← Nat.pow_add]; exact a.e.power (by omega)

theorem gq (a : Params) : a.G*a.Q ≤ a.e.N := by
  simpa using a.Garea (by decide : 0 ≤ 61)

theorem H_space (a : Params) : Dense.area a.core ≤ 3*a.e.N := by
  obtain ⟨hs,_,hk,_⟩ := a.H_bound
  have hn := Nat.le_trans hs (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_eq a.area)
    (Nat.mul_le_mul_left a.e.N (Nat.pow_le_pow_left a.e.tiny 3))))
  change Dense.classes a.core*(a.groups*a.H.body) ≤ _
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos a.e.zp : 0 < a.e.Z^3)
  rw [Nat.mul_assoc 3]
  apply Nat.le_trans _ hn
  apply Nat.le_trans _ (Nat.mul_le_mul_left a.H.body (Nat.le_trans
    (a.e.power (by decide : 322+3 ≤ 1024)) hk))
  rw [Nat.pow_add a.e.Z 322 3]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a.copies))
  exact Nat.le_of_eq (by ac_rfl)

theorem dense_space (a : Params) : Dense.words a.core ≤ 6*a.e.N := by
  have hh : a.G*a.d ≤ a.e.N := Nat.le_trans (Nat.mul_le_mul_left _ a.dq) a.gq
  have ht : a.e.Z*(a.G*a.d) ≤ a.e.N := by
    rw [Nat.mul_comm]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a.dq))
    simpa using a.Garea (by decide : 1 ≤ 61)
  have := a.H_space
  change a.G*a.sim.D + (a.e.Z*(a.G*a.sim.D)+a.e.Z*(a.G*a.sim.D))+Dense.area a.core ≤ _
  rw [a.dim]; omega

theorem five {r : Nat} (hr : 6 ≤ r) : 5*r ≤ 2^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r=5
    · subst r; decide
    have := ih (by omega)
    rw [Nat.pow_succ]; omega

theorem small5 (a : Params) : a.e.t^5 ≤ a.e.Z := by
  unfold Scheme.Z
  rw [a.e.eq,← Nat.pow_mul,Nat.mul_comm]
  exact Nat.pow_le_pow_right (by decide) (five a.big)

theorem failures (a : Params) (P : Prefixes) :
    a.e.M^2*(a.core.graph P).failures a.e.Z a.B ≤ 8*a.e.N := by
  have hh : a.e.Z*(a.B*(a.core.graph P).failures a.e.Z a.B) ≤ a.G*(a.G*a.sim.D) :=
    Ref.Graph.exceptions ..
  rw [a.dim] at hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos a.e.zp a.bp)
  rw [show a.e.Z*a.B*(a.e.M^2*(a.core.graph P).failures a.e.Z a.B) =
    a.e.M^2*(a.e.Z*(a.B*(a.core.graph P).failures a.e.Z a.B)) by ac_rfl]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hh)
  rw [Nat.pow_two,show a.e.M*a.e.M*(a.G*(a.G*a.d)) = a.G*a.e.M*(a.G*a.e.M)*a.d by ac_rfl,
    a.GQ,a.area,d,← a.Bt]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a.small5))
  rw [show a.e.t^5 = a.e.t^3*a.e.t*a.e.t by rw [← Nat.pow_succ,← Nat.pow_succ]]
  exact Nat.le_of_eq (by ac_rfl)

theorem common_space (a : Params) (A : List Nat) : a.common.words A ≤ 18*a.e.N := by
  have hg := Nat.le_trans a.g_le a.QN
  have ht := Nat.le_trans (Nat.mul_le_mul_left a.G a.g_le) a.gq
  have hb := Nat.le_trans (Nat.mul_le_mul_left a.G a.BQ) a.gq
  have := a.dense_space
  have := a.failures (a.common.P A)
  rw [Common.words,Ref.Core.space_eq]
  change a.G*a.B+(Dense.words a.core+(a.G+(a.G*(2*a.G)+
    a.e.M^2*(a.core.graph (a.common.P A)).failures a.e.Z a.B))) ≤ _
  rw [Nat.mul_left_comm a.G 2]
  omega

end Params

end RangeMode.Thinner
