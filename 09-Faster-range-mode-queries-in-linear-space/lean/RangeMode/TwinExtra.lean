module

public import RangeMode.TwinLoss

@[expose] public section

namespace RangeMode.Twin
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Params


theorem failures (a : Params) (P : Prefixes) :
    a.M^2*(a.core.graph P).failures a.Z a.B ≤ a.W := by
  have hh : a.Z*(a.B*(a.core.graph P).failures a.Z a.B) ≤ a.G*(a.G*a.sim.D) :=
    Ref.Graph.exceptions ..
  rw [a.dim] at hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos a.zp a.bp)
  rw [show a.Z*a.B*(a.M^2*(a.core.graph P).failures a.Z a.B) =
    a.M^2*(a.Z*(a.B*(a.core.graph P).failures a.Z a.B)) by ac_rfl]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hh)
  rw [Nat.pow_two,show a.M*a.M*(a.G*(a.G*a.d)) = a.G*a.M*(a.G*a.M)*a.d by ac_rfl,
    a.GQ,a.area,d,Nat.mul_assoc a.B]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ a.quartic) (Nat.mul_le_mul_left _ a.quartic))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a.small8))
  rw [show a.t^8 = a.t^4*a.t^4 from Nat.pow_add a.t 4 4]
  exact Nat.le_of_eq (by ac_rfl)


theorem problems (a : Params) (P : Prefixes) :
    sumMask a.G a.G (a.grid.lost P) ≤ (a.core.graph P).failures a.Z a.B +
      sumMask a.G a.G (a.grid.step P false).E + sumMask a.G a.G (a.grid.step P true).E := by
  have tr : sumMask a.G a.G (a.grid.step P true).E =
      sumMask a.G a.G (fun g h => (a.grid.step P true).E h g) := by
    unfold sumMask weight; rw [total_flip]
  rw [tr]
  change total a.G (fun g => weight a.G (a.grid.lost P g)) ≤
    total a.G (fun g => weight a.G (a.core.bad P a.B g)) + _ + _
  simp only [sumMask,← total_add]
  apply total_le; intro g _
  simp only [weight,← total_add]
  apply total_le; intro h _
  change bit (a.core.bad P a.B g h || (a.grid.step P false).E g h ||
    (a.grid.step P true).E h g) ≤ _
  cases a.core.bad P a.B g h <;> cases (a.grid.step P false).E g h <;>
    cases (a.grid.step P true).E h g <;> decide

theorem extra_space (a : Params) (P : Prefixes) : a.grid.extra P ≤ 8*a.W := by
  have h := Nat.mul_le_mul_left (a.M^2) (a.problems P)
  rw [Nat.mul_add,Nat.mul_add] at h
  have := a.failures P
  have := a.waiting_words P true
  have := a.waiting_words P false
  have := Nat.le_trans a.g_le a.QW
  have := Nat.le_trans (Nat.mul_le_mul_left a.G a.g_le) a.gq
  rw [Grid.space_eq]
  change a.G+(a.G*(2*a.G)+a.M^2*sumMask a.G a.G (a.grid.lost P)) ≤ _
  rw [Nat.mul_left_comm a.G 2]; omega

end Params

end RangeMode.Twin
