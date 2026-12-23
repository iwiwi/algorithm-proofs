module

public import Diameter.CycleSolver
public meta import Diameter.CycleSolver

@[expose] public section

/-! Execute the separator from the input arrays, without a supplied tree. -/

namespace SeparatorTest

open Diameter Planar.QCircuit

abbrev Parser := StateM (List String)

def number : Parser Nat := do
  match ← get with
  | [] => return 0
  | x::xs =>
    set xs
    return x.toNat?.getD 0

def vec (n : Nat) (p : Parser α) : Parser (Array α) := do
  return ((← (List.range n).mapM fun _ => p)).toArray

def inRange (n i : Nat) : Fin (n+1) :=
  ⟨i % (n+1),Nat.mod_lt _ (Nat.succ_pos n)⟩

def incidence : Parser (Nat × Nat × Nat × Nat) := do
  return (← number,← number,← number,← number)

def process : Parser String := do
  let n := (← number)-1
  let h := (← number)-1
  let f := (← number)-1
  let s ← number
  let d ← vec (h+1) incidence
  let w ← vec (f+1) number
  let A : Layout (Fin (n+1)) (Fin (h+1)) :=
    ⟨fun e => inRange n d[e.val]!.1,fun e => inRange h d[e.val]!.2.1,
      fun e => inRange h d[e.val]!.2.2.1⟩
  let g : Separator.Data _ _ _ (n+1) (h+1) (f+1) :=
    ⟨A,fun e => inRange f d[e.val]!.2.2.2,Index.fin _,Index.fin _,Index.fin _⟩
  let k := depth (n+h+f+5)
  let z := Separator.solve g (inRange h s) (fun t => w[t.val]!) k
  if z.work > Separator.cost (n+1) (h+1) (f+1) k then return "bad cost"
  return String.ofList (g.faces.list.map fun x => if z.out x then 'a' else 'b')

end SeparatorTest

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (out,rest) := SeparatorTest.process.run (line.trimAscii.toString.splitOn " ")
    if !rest.isEmpty then throw (IO.userError "trailing data")
    IO.println out
