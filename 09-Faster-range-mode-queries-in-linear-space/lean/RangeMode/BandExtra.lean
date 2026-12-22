module

public import RangeMode.BandLoss

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Params
set_option exponentiation.threshold 1024

theorem failures (a : Params) (P : Prefixes) :
    a.M^2*(a.core.graph P).failures a.Z a.B*a.t ≤ a.W := by
  have hh : a.Z*(a.B*(a.core.graph P).failures a.Z a.B) ≤ a.G*(a.G*a.sim.D) :=
    Ref.Graph.exceptions ..
  rw [a.dim] at hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos a.zp a.bp)
  rw [show a.Z*a.B*(a.M^2*(a.core.graph P).failures a.Z a.B*a.t) =
    a.M^2*(a.Z*(a.B*(a.core.graph P).failures a.Z a.B))*a.t by ac_rfl]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))
  rw [Nat.pow_two,show a.M*a.M*(a.G*(a.G*a.d)) = a.G*a.M*(a.G*a.M)*a.d by ac_rfl,
    a.GQ,a.area,d,Nat.mul_assoc a.B]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ a.quartic) (Nat.mul_le_mul_left _ a.quartic)))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a.small8))
  rw [show a.t^8 = a.t^4*a.t^4 from Nat.pow_add a.t 4 4]
  exact Nat.le_of_eq (by ac_rfl)


theorem problems (p : Twin.Grid) (P : Prefixes) :
    sumMask p.G p.G (p.lost P) ≤ (p.a.graph P).failures p.a.b.Z p.B +
      sumMask p.G p.G (p.step P false).E + sumMask p.G p.G (p.step P true).E := by
  have tr : sumMask p.G p.G (p.step P true).E =
      sumMask p.G p.G (fun g h => (p.step P true).E h g) := by
    unfold sumMask weight; rw [total_flip]
  rw [tr]
  change total p.G (fun g => weight p.G (p.lost P g)) ≤
    total p.G (fun g => weight p.G (p.a.bad P p.B g)) + _ + _
  simp only [sumMask,← total_add]
  apply total_le; intro g _
  simp only [weight,← total_add]
  apply total_le; intro h _
  change bit (p.a.bad P p.B g h || (p.step P false).E g h ||
    (p.step P true).E h g) ≤ _
  cases p.a.bad P p.B g h <;> cases (p.step P false).E g h <;>
    cases (p.step P true).E h g <;> decide

theorem scaledG (a : Params) : a.G*a.G*a.t ≤ a.W :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a.g_le)) a.scaled0

theorem extra_space (a : Params) (p : Twin.Grid) (hs : p.s=a.screen) (P : Prefixes) :
    p.extra P*a.t ≤ 8*a.W := by
  have h := problems p P
  unfold Twin.Grid.G Twin.Grid.a Twin.Grid.B at h
  rw [hs] at h
  change sumMask a.G a.G (p.lost P) ≤ (a.core.graph P).failures a.Z a.B +
      sumMask a.G a.G (p.step P false).E + sumMask a.G a.G (p.step P true).E at h
  have h' := Nat.mul_le_mul_right a.t (Nat.mul_le_mul_left (a.M^2) h)
  rw [Nat.mul_add,Nat.mul_add,Nat.add_mul,Nat.add_mul] at h'
  have := a.failures P
  have := a.waiting_words p hs P true
  have := a.waiting_words p hs P false
  have := a.scaledG
  have := Nat.le_trans (Nat.mul_le_mul_right a.t (Nat.le_mul_of_pos_right a.G a.gp)) a.scaledG
  rw [Twin.Grid.space_eq]
  unfold Twin.Grid.G Twin.Grid.a; rw [hs]
  change (a.G+(a.G*(2*a.G)+a.M^2*sumMask a.G a.G (p.lost P)))*a.t ≤ _
  rw [Nat.mul_left_comm a.G 2,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]; omega

end Params

end RangeMode.Band
