module

public import Diameter.Machine.FullPass
public import Diameter.Machine.Input
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

realize_program_with Analysis.concrete by intros; simp; omega
realize_as Analysis.solveOriginal by Analysis.concrete using Analysis.concrete_eq

realize_program Signed.recover
realize_program_with Signed.result by pay_pass
realize_program_with Signed.oneRow by pay_pass
realize_program_with Signed.direct by
  intros
  simp [Direct.arcs,Index.length]
  omega
realize_program_with Instance.mainBranch by intros; simp
realize_program_with Instance.solve by
  intros
  split
  · dsimp only; split <;> simp [Meter.add, Signed.result] <;> omega
  simp
