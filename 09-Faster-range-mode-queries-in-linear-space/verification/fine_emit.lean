module

public import RangeMode.FineUniform
meta import RangeMode.FineUniform

@[expose] public section

/-! Print the actual finite fine-grid programs in a simple textual format.
The listing and the external interpreter are only for supplementary tests. -/
open RangeMode.RAM RangeMode.Concrete

def opName : Op → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .rem => "rem"
  | .band => "and"
  | .bor => "or"
  | .bxor => "xor"
  | .shl => "shl"
  | .shr => "shr"

def line : Instr → String
  | .const d x => s!"const {d} {x}"
  | .binary op d a b => s!"{opName op} {d} {a} {b}"
  | .load d a => s!"load {d} {a}"
  | .store a b => s!"store {a} {b}"
  | .branchLE a b j => s!"le {a} {b} {j}"
  | .halt => "halt"

def showMachine (name : String) (p : Program) : IO Unit := do
  IO.println s!"{name} {p.length}"
  for i in p do IO.println (line i)

open RangeMode.Fine

def main : IO Unit := do
  showMachine "build2" (prepareCmd 2).program
  showMachine "build4" (prepareCmd 4).program
  showMachine "query" queryCmd.program
  showMachine "dispatch" dispatch.program
  showMachine "finish" finish.program
