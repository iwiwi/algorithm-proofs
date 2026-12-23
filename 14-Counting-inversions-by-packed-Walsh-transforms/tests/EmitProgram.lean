module

import Fast.Main
meta import Fast.Main

open Inv.RAM

/- Emit a compact prefix tree for an independent interpreter. No generated
artifact is imported by the formal proof. -/

private def opSymbol : Op → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .rem => "%"
  | .shl => "L"
  | .shr => "R"
  | .lt => "<"

private def encodeExpr : E → String
  | .lit k => "lit " ++ toString k
  | .reg i => "reg " ++ toString i
  | .read b a => "load " ++ toString b.val ++ " " ++ encodeExpr a
  | .bin op a b => opSymbol op ++ " " ++ encodeExpr a ++ " " ++ encodeExpr b

private def encodeCode : Code → String
  | .skip => "skip"
  | .store b a v =>
    "store " ++ toString b.val ++ " " ++ encodeExpr a ++ " " ++ encodeExpr v
  | .seq p q => "seq " ++ encodeCode p ++ " " ++ encodeCode q
  | .bind i e p => "bind " ++ toString i ++ " " ++ encodeExpr e ++ " " ++ encodeCode p
  | .branch e p q => "branch " ++ encodeExpr e ++ " " ++ encodeCode p ++ " " ++ encodeCode q
  | .repeat i e p => "repeat " ++ toString i ++ " " ++ encodeExpr e ++ " " ++ encodeCode p

/- Compress repeated subtrees in one multiplication expression. IDs count
from zero and are assigned only after all children have been visited.
This affects the external value tests only. -/
private abbrev Node := String × Nat × Nat
private abbrev Graph := Std.HashMap Node Nat × Array Node

private def insertNode (n : Node) (g : Graph) : Nat × Graph :=
  match g.1[n]? with
  | some i => (i,g)
  | none => (g.2.size, g.1.insert n g.2.size, g.2.push n)

private def share : E → Graph → Nat × Graph
  | .lit n, g => insertNode ("lit", n, 0) g
  | .reg n, g => insertNode ("reg", n, 0) g
  | .read b e, g =>
    let (i,g) := share e g
    insertNode ("load", b.val, i) g
  | .bin op e f, g =>
    let (i,g) := share e g
    let (j,g) := share f g
    insertNode (opSymbol op, i, j) g

/- Factor just the two large subprograms for independent testing. The equality
checks that this schedule specializes to the actual restricted program.
The interpreter uses the ordinary versions of these subprograms. -/
namespace TestPlane
open Fast.Geo

private def cornerCode (rank vec : Code) (x y dest : Bank) (s t : Bool) : Code :=
  let axis := fun b d u => Code.seq (call (fillRank b u) rank) (save d (.read 0 (atE u)))
  let firstJob := Code.seq (call (populate false) vec) (save 8 lastEntry)
  let secondJob := Code.seq (call (populate true) vec) (save dest (.bin .sub (high 8 cur) lastEntry))
  .seq (axis x 6 s) (.seq (axis y 7 t) (.seq firstJob secondJob))

private def schedule (rank vec : Code) : Code :=
  let job := cornerCode rank vec
  .seq (.seq (job 1 3 10 false false) (.seq (job 0 2 11 true true)
    (.seq (job 0 3 12 true false) (job 1 2 13 false true)))) packOut

example : schedule (Fast.Shift.restricted Fast.Tab.ranking)
    (Fast.Shift.restricted Fast.Vec.onWords) = Fast.Geo.program := rfl

def exportJobs : String :=
  encodeCode (schedule (.bind 998 (.lit 0) .skip) (.bind 999 (.lit 0) .skip))
    |>.replace "bind 998 lit 0 skip" "rankJob"
    |>.replace "bind 999 lit 0 skip" "vectorJob"
end TestPlane

open Fast.Tab

public def main (args : List String) : IO Unit := do
  if args == ["fast"] then
    IO.println ("count " ++ encodeCode countCode)
    IO.println ("transpose " ++ encodeCode Fast.Tab.transpose)
    IO.println ("vector " ++ encodeCode Fast.Vec.startCount)
    for (b,t) in Fast.Vec.library do
      IO.println ("bank" ++ toString b.val ++ " " ++ encodeCode (generate b t))
    for z in slots do
      if z.i != 10 && z.i != 11 then
        IO.println ("slot" ++ toString z.i ++ " " ++ encodeCode (z.form.term.compile 22 (seedReg z.i)))
  else if args == ["arithmetic"] then
    IO.println ("prepare " ++ encodeCode Fast.Arith.prepare)
    IO.println ("divide " ++ encodeExpr (Fast.Arith.divideE (.reg 1) (.reg 2)))
    IO.println ("remain " ++ encodeExpr (Fast.Arith.remainE (.reg 1) (.reg 2)))
  else if args == ["product"] then
    IO.println ("startup " ++ encodeCode Fast.Shift.startup)
    let (root,_,nodes) := share (Fast.Shift.opE .mul (.reg 1) (.reg 2)) (∅,#[])
    IO.println root
    for (op,i,j) in nodes do
      IO.println s!"{op} {i} {j}"
  else if args == ["words"] then
    IO.println ("words " ++ encodeCode onWords)
    IO.println ("entries " ++ encodeCode Fast.Vec.onWords)
  else if args == ["geometry"] then
    IO.println ("rankJob " ++ encodeCode ranking)
    IO.println ("geometry " ++ TestPlane.exportJobs)
  else if args == ["vector"] then
    IO.println (encodeCode Fast.Vec.program)
  else if args.isEmpty then
    IO.println (encodeCode Fast.Tab.program)
  else
    throw (IO.userError "expected no argument, arithmetic, fast, geometry, product, vector or words")
