module

public import Diameter.Phase.Full

@[expose] public section

/-!
Exercise the six-pass arithmetic on small graphs. The ordinary driver
uses a fallback below its asymptotic cutoff. Here the endpoint and
farthest queries use all-source Dijkstra on the two actual subdivisions.
The component and geometric routines are tested in their own harnesses.
-/

namespace PhaseTest

open Diameter Planar.QCircuit Signed Divide

variable {n h : Nat}

def solve (A : Layout (Fin n) (Fin h)) (W : Nat) (q : Fin h → Nat)
    (r : Reward (Fin n)) : Nat × Nat × Array Int :=
  let I := Index.fin n
  let J := Index.fin h
  let s := (Average.period J q (depth (Phase.allowance n))).out
  let c := Average.shrinkBy q s
  let m := cuts c W
  let t := (enumerate J m).out
  let ii := I.sum t.ix
  let jj := J.sum (t.ix.times Index.bool)
  let B := edgeMap A m
  let cost := price m c (width W)
  let es := Seeded.backwards (Direct.arcs B jj cost)
  let reward := Phase.rescale r s
  let query := (Slots.store I fun x =>
    let dist := (Seeded.toward ii es (.inl x) (depth (n+h+t.n*3))).out
    Meter.highest (fun y =>
      ⟨(reward.fromSource x).value (home A y) (Seeded.read ii dist y),1⟩) ii.list).out
  (s,t.n,query)

def examine (A : Layout (Fin n) (Fin h)) (w : Fin h → Int) (o : Fin n) (W : Nat)
    (P b : Int) : List Int :=
  let I := Index.fin n
  let J := Index.fin h
  let a := slowPrice A I J w
  let p := (Average.origin A I J o w (Slots.atKey I a.out) (depth (n+h))).out
  let arcs := Direct.arcs A J (trim A w p (Average.universal n))
  let d := (Slots.store I fun y => Seeded.toward I arcs y (depth (n+h))).out
  let raw := (Slots.store J fun i =>
    ⟨Seeded.read I (Slots.atKey I d (A.vertex i)) (A.End i),1⟩).out
  let q := Average.data J raw
  let u := Phase.transform Phase.coarse P b q
  let v := Phase.transform Phase.fine P b q
  let first := solve A W u (Reward.units (fun x => -p x))
  let H := Slots.atKey I first.2.2
  let call := fun j => solve A W v (Phase.colored n P b p H j)
  let rows := (List.range 5).map call
  let y := Phase.batch n P b H (fun j => ⟨Slots.atKey I (rows[j]!.2.2),1⟩)
  let z := (result I p y).out
  [z.1,first.1,first.2.1,rows[0]!.1,rows[0]!.2.1] ++ z.2 ++ I.list.map p ++
    I.list.map H ++ rows.flatMap (fun a => a.2.2.toList)

abbrev Input := StateT (List String) IO

def integer : Input Int := do
  let s::xs ← get | throw (IO.userError "truncated case")
  set xs
  let some i := s.toInt? | throw (IO.userError "expected integer")
  return i

def index (n : Nat) : Input (Fin n) := do
  let i ← integer
  if e : 0 ≤ i ∧ i.toNat < n then return ⟨i.toNat,e.2⟩
  throw (IO.userError "invalid index")

def column (h : Nat) (f : Input α) : Input (Fin h → α) := do
  let a ← (List.range h).mapM fun _ => f
  if e : a.length = h then return fun i => a[i.val]'(by rw [e]; exact i.isLt)
  throw (IO.userError "column length mismatch")

def parse : Input (List Int) := do
  let n := (← integer).toNat
  let h := (← integer).toNat
  let W := (← integer).toNat
  let o ← index n
  let A : Layout (Fin n) (Fin h) := ⟨← column h (index n),← column h (index h),← column h (index h)⟩
  let w ← column h integer
  return examine A w o W (← integer) (← integer)

end PhaseTest

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (out,rest) ← PhaseTest.parse.run (line.trimAscii.toString.splitOn " ")
    if !rest.isEmpty then throw (IO.userError "trailing data")
    IO.println (String.intercalate " " (out.map toString))
