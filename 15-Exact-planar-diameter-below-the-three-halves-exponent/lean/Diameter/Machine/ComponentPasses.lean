module

public import Diameter.Machine.LeafPasses
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! The two depth first passes, including the duplicated block lists. -/

realize_rec Strong.forest by
  intro V n I a j f xs s U
  cases f
  · simp [Safe]
  cases xs
  · simp [Safe]
  simp only
  split <;> simp [Safe,reserve,Meter.add,Nat.mul_add] <;> omega

realize_rec Strong.sweep by
  intro V n I b f xs s j U
  pay_cases xs

realize_raw Strong.two
realize_program_with Strong.adjacency by pay_pass
realize_program Strong.finish
realize_program_with Strong.label by
  intros
  simp [Strong.two,Slots.store,Meter.add]
  omega

realize_program Tiny.oneZero
realize_program_with Tiny.links by
  intro V b xs
  have c : mapFee xs (fun x => (Tiny.block b.no x).work) ≤
      (Meter.gatherAll xs (Tiny.block b.no)).work := by
    induction xs <;> simp [mapFee,Meter.gatherAll,Planar.Credit.total] at * <;> omega
  simp [Meter.add]
  omega
realize_program_with Tiny.component by pay_pass
