module

public import Diameter.Machine.LocalTables
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! Accounting for the passes over filtered vertex and dart sets. -/

realize_program_with Multiple.solve by
  intro V D n h dec i j A I J w order flag m source k
  have e := List.length_filter_le (fun x => !flag (A.vertex x)) J.list
  simp [Meter.add,Index.length] at *
  omega
realize_program_with Components.labels by
  intro V D n h A I J p k
  have e := List.length_filter_le (fun x => p (A.vertex x) && p (A.End x)) J.list
  simp [Meter.add,Index.length] at *
  omega
realize_program_with Tiny.table by pay_pass
realize_program_with Opening.Compact.searchLeaf by
  intros
  split <;> simp [Meter.add] <;> omega
realize_program_with SignalForest.solve by
  intro V D n h A I J start keep k
  have e := List.length_filter_le (fun x => keep x) J.list
  simp [Index.length] at *
  omega
realize_program_with Opening.Panel.instructions by
  intro X Y F G u face n k r p o l v z x
  cases h : v.via x <;> simp [Meter.add] <;> omega
realize_program_with Cuts.Frame.Scene.query by
  intros
  simp [Meter.batch_length, Index.length]
  omega
realize_program_with Envelope.SheetRows.make by pay_pass
realize_program_with Cluster.round by pay_pass
realize_program_with Polygon.edges by
  intros
  split <;> simp [Meter.add] <;> omega
realize_program_with Search.Memo.signal by
  intros
  split <;> simp [Meter.add] <;> omega
