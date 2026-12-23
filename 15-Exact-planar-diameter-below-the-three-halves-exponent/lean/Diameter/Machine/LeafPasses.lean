module

public import Diameter.Machine.ClusterPasses
public import Diameter.Machine.ShortViews
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000


/-! Nested small-partition data and interval searches. -/

realize_program Diameter.Opening.Compact.make
realize_program Diameter.Carve.leafGroup
realize_program Diameter.Carve.leafLayer
realize_program Diameter.Probe.make
realize_program Diameter.Opening.Panel.strings
realize_program Diameter.Opening.Panel.independent
realize_program_with Diameter.Opening.Panel.explicitRows by
  intros
  simp [Meter.add]
  omega
realize_program_with Diameter.Opening.Panel.materialize by
  intros
  split <;> simp [Meter.add] <;> omega
realize_program Diameter.Opening.Panel.assemble
realize_program Diameter.Cuts.Frame.Scene.install
realize_program Diameter.Cuts.Frame.Scene.solve
realize_program Diameter.Search.Memo.execute

realize_program_with Trees.convert by pay_pass
realize_program_with Search.SeedArray.solveAll by pay_pass
realize_program_with Tiny.compressBlock by
  intros
  simp [Meter.add]
  omega
