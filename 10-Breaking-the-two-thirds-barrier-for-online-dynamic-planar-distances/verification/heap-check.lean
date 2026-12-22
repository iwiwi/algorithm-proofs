module
public meta import Planar.QAssemble
meta section

/- Executable regression runner. Expects lines from tests.heap_input.
   This file is outside the kernel theorem list. -/
open Planar.QFast

def decodeOpt (z : Nat) := if z = 0 then none else some (z-1)

def tile (x : List Nat) : Tile Nat × List Nat :=
  let n := x[0]?.getD 0
  let m := x[1]?.getD 0
  let row := ((x.drop 2).take n).toArray
  let col := ((x.drop (2+n)).take m).toArray
  let cost := ((x.drop (2+n+m)).take (n*m)).toArray
  (⟨n,m,fun i => row[i]?.getD 0,fun j => col[j]?.getD 0,
    fun i j => cost[i*m+j]?.getD 0⟩,x.drop (2+n+m+n*m))

def tiles : Nat → List Nat → Tiles Nat × List Nat
  | 0,x => ([],x)
  | k+1,x =>
    let y := tile x
    let z := tiles k y.2
    (y.1::z.1,z.2)

def checkCase (i : Nat) (line : String) : IO (Nat × Nat) := do
  let tok := (line.splitOn " ").map fun s => s.toNat?.getD 0
  let n := tok[0]?.getD 0
  let k := tok[1]?.getD 0
  let init := (tok.drop 2).take n
  let (T,w) := tiles k (tok.drop (2+n))
  unless w.length = n do throw (IO.userError s!"format {i}")
  let b := assemble 0 T (List.range n) fun j => decodeOpt (init[j]?.getD 0)
  let R := b.solve n
  let values := (List.range n).map fun j => (R.result j).elim 0 Nat.succ
  unless values = w do throw (IO.userError s!"mismatch {i}  {values}  {w}")
  let cost := b.initCost+R.work
  unless cost ≤ tariff (n+grid T) n do throw (IO.userError s!"cost {i}")
  return (n,cost)

public meta def main : IO Unit := do
  let stdin ← IO.getStdin
  let rows := (← stdin.readToEnd).splitOn "\n"
  let mut i := 0
  let mut labels := 0
  let mut most := 0
  for line in rows do
    unless line.isEmpty do
      let (n,k) ← checkCase i line
      labels := labels + n
      most := max most k
      i := i+1
  if i = 0 then throw (IO.userError "empty input")
  IO.println s!"{i} searches, {labels} labels checked, largest heap event count {most}"
