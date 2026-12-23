module

public import Diameter.Machine.IndexRules
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-!
# Concrete array materialization and indexed maps
-/

realize_program_with Meter.batch by
  intro X Y xs f
  induction xs <;> simp [mapFee,Planar.Credit.total] at * <;> omega

realize_program_with Meter.array by
  intro X Y xs f
  induction xs <;> simp [mapFee,Planar.Credit.total] at * <;> omega

realize_program_with Meter.gatherAll by
  intro X Y xs f
  induction xs <;> simp [mapFee,Planar.Credit.total] at * <;> omega

realize_program_with Wide.build by
  intro X Y xs f
  induction xs <;> simp [mapFee] at * <;> omega

realize_program_with Wide.gather by
  intro X Y xs f
  induction xs <;> simp [mapFee] at * <;> omega

realize_program Meter.tabulate

realize_record Index
realize_record Layout
realize_record Layout.Sphere
realize_record Seeded.Edge
realize_record Enumeration

realize_program Layout.End
realize_program Layout.next
realize_program Index.fin
realize_program Index.change
realize_program Index.sum
realize_program Index.times
realize_program Index.list
realize_program Cycles.code

realize_program_with Slots.store by
  intro n V X I f
  simp [Meter.add]
  omega

realize_program Slots.atKey

realize_program_with Slots.pick by
  intro n V I p v
  simp [Index.length]
  omega

realize_program Seeded.root
realize_program Seeded.backwards
