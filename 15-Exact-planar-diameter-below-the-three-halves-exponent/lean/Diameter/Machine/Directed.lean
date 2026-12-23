module

public import Diameter.Machine.Average
public import Diameter.Signed.Driver
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! Dispatch on size and on the computed number of strong components. -/

realize_program Instance.absent
realize_program Signed.opened
realize_program_with Signed.check by
  intro X Y n h A I J w M
  have a := List.length_filter_le (fun d => !(decide (w d = (M : Int)))) J.list
  simp [Index.length] at a ⊢
  omega

realize_program Instance.sphereD
realize_program_with Instance.finiteLarge by intros; simp
realize_program_with Instance.finitePart by
  intros
  split <;> simp
realize_program Instance.components
realize_program_with Instance.solveDirected by
  intros
  split
  · simp only
    split <;> simp [Meter.add] <;> omega
  simp
