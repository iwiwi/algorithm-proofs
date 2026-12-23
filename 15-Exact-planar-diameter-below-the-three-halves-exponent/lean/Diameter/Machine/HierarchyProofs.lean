module

public import Diameter.Machine.LayerProofs
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! The shared panel searches and the calls at the root of the hierarchy. -/

realize_program_with Opening.Panel.far by
  intros
  simp
  omega
realize_program_with Opening.Panel.prepare by
  intros
  simp [Meter.add]
  omega
realize_program_with Carve.full by intros; simp
realize_program_with Start.hierarchy by
  intros
  simp
  omega
realize_program_with Opening.Compact.process by
  intro X Y F G u face n h f k o S tri ok q a clear bonus v b s i
  cases b <;> simp [Opening.Panel.call,Opening.Panel.run,Meter.add] <;>
    split <;> (first | simp <;> omega | split <;> simp <;> omega)
