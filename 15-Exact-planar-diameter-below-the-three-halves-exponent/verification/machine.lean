module

public import Diameter.Machine.Evaluator
public import Diameter.Bands.Uniform
public import Diameter.Phase.Uniform
public import Diameter.Hub.Uniform
public meta import Diameter.Machine.Emit

@[expose] public section

/-!
Run the five entry programs on ordinary arrays.
Also test both the metered and compiled strong component passes.
This is a test harness, outside the proof project.
-/

namespace MachineTest

open Diameter Diameter.Machine Planar.QCircuit

def groups (n : Nat) (es : List (Fin n × Fin n)) : Meter (Nat × List Nat) :=
  let r := Strong.label (Index.fin n) es
  ⟨(r.out.1,(Index.fin n).list.map r.out.2),r.work+2*n+1⟩

realize_program_with groups by
  intros
  simp [Index.length]
  omega

abbrev Input := StateT (List String) IO

def readInt : Input Int := do
  let s::xs ← get | throw (IO.userError "truncated case")
  set xs
  let some i := s.toInt? | throw (IO.userError "integer expected")
  return i

def readNat : Input Nat := do
  let n ← readInt
  if n < 0 then throw (IO.userError "natural number expected")
  return n.toNat

def readFin (n : Nat) : Input (Fin n) := do
  let x ← readNat
  if e : x < n then return ⟨x,e⟩
  throw (IO.userError "invalid endpoint")

def runCode (p : Code) (s : Word) : Input (Word × Nat) := do
  let some v := evaluate 1000000 p s | throw (IO.userError "machine stopped without output")
  return v

def testDiameter (mode : Nat) : Input String := do
  let n ← readNat
  let h ← readNat
  let f ← readNat
  let W ← readNat
  let cols ← (List.range 5).mapM (fun _ => do
    let cells ← (List.range h).mapM (fun _ => do return Word.int (← readInt))
    return Word.seq cells)
  let input := (([n,h,f,W].map Word.number) ++ cols).foldr Word.pair (.int 0)
  let (x,t) ← if mode == 3 then do
    let count ← readNat
    let ss ← (List.range count).mapM fun _ => do
      let p ← readInt
      let r ← readInt
      let b ← readInt
      return Word.pair (.int p) (.pair (.int r) (.int b))
    runCode Instance.bandProgram (.pair (.seq ss) input)
  else if mode == 4 then do
    let o ← readNat
    let P ← readNat
    let b ← readNat
    runCode Instance.phaseProgram (.pair (.number o) (.pair (.number P) (.pair (.number b) input)))
  else if mode == 5 then do
    let count ← readNat
    let os ← (List.range count).mapM fun _ => do return Word.number (← readNat)
    let c ← (List.range h).mapM fun _ => do return Word.int (← readInt)
    runCode Instance.hubProgram (.pair (.number n) (.pair (.seq os) (.pair (.seq c) input.right)))
  else if mode == 2 then runCode Instance.signedProgram input
  else runCode Instance.program input
  let .pair (.int d) (.seq entries) := x | throw (IO.userError "expected a report")
  let ys ← entries.mapM fun v => do
    let .int a := v | throw (IO.userError "expected an eccentricity")
    return toString a
  return String.intercalate " " (toString d :: toString t :: ys)

def testGroups : Input String := do
  let n ← readNat
  let m ← readNat
  let es ← (List.range m).mapM (fun _ => do return (← readFin n,← readFin n))
  let s := Word.pair (.number n) (.pair
    (.seq (es.map fun e => Word.pair (.number e.1.val) (.number e.2.val))) (.int 0))
  let (x,t) ← runCode groups.machineCode s
  let g := groups n es
  let labels := x.right.list.map Word.nat
  if x.left.nat != g.out.1 || labels != g.out.2 then
    throw (IO.userError "component programs disagree")
  return String.intercalate " " ((t::g.out.1::labels).map toString)

def dispatch : Input String := do
  let id ← readNat
  if id == 1 then testGroups else testDiameter id

end MachineTest

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (out,rest) ← MachineTest.dispatch.run (line.trimAscii.toString.splitOn " ")
    if !rest.isEmpty then throw (IO.userError "trailing data")
    IO.println out
