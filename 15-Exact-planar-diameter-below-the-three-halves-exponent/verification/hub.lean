module

public import Diameter.Many.Full

@[expose] public section

/-!
Check nested searches, the pairs of hub vectors, the exact period and the
reported eccentricities. Use Dijkstra on the subdivision to
evaluate the affine rewards at small sizes.
-/

namespace HubTest

open Diameter Planar.QCircuit Signed Divide

variable {n h : Nat}

def examine (A : Layout (Fin n) (Fin h)) (w : Fin h → Int) (o : Fin n) (W : Nat)
    (actual : Fin h → Int) (os : List (Fin n)) : List Int :=
  let I := Index.fin n
  let J := Index.fin h
  let a := slowPrice A I J w
  let p := (Average.origin A I J o w (Slots.atKey I a.out) (depth (n+h))).out
  let arcs := Direct.arcs A J (trim A w p (Average.universal n))
  let d := (Slots.store I fun y => Seeded.toward I arcs y (depth (n+h))).out
  let raw := (Slots.store J fun i =>
    ⟨Seeded.read I (Slots.atKey I d (A.vertex i)) (A.End i),1⟩).out
  let q := Average.data J raw
  let s := (Average.period J q (depth (Average.universal n))).out
  let c := Average.shrinkBy q s
  let m := cuts c W
  let t := (enumerate J m).out
  let ii := I.sum t.ix
  let jj := J.sum (t.ix.times Index.bool)
  let B := edgeMap A m
  let cost := price m c (width W)
  let es := Seeded.backwards (Direct.arcs B jj cost)
  let ds := (Slots.store I fun x => Seeded.toward ii es (.inl x) (depth (n+h+t.n*3))).out
  let dist (x : Fin n) := Seeded.read ii (Slots.atKey I ds x)
  let r := Slots.atKey I (slowPrice A I J actual).out
  let ws := os.map fun y =>
    let u := (Average.origin A I J y actual r (depth (n+h))).out
    let v := (Average.origin A I J y (Hub.mirror A actual) (fun x => -r x) (depth (n+h))).out
    ((Hub.save I u).out,(Hub.save I v).out)
  let get (q : Many.Tags) : Meter (Array Int) :=
    let reward := Phase.rescale (Many.reward I p q) s
    let query := (Slots.store I fun x =>
      Meter.highest (fun y =>
        ⟨(reward.fromSource x).value (home A y) (dist x y),1⟩) ii.list).out
    Hub.save I (fun x => Slots.atKey I query x + p x)
  let g := Many.solve I (Phase.size n) get ws
  let z := (result I (fun _ => 0) ⟨Slots.atKey I g.out,0⟩).out
  [z.1,s,t.n] ++ z.2 ++ I.list.map p ++ ws.flatMap (fun k => k.1.toList ++ k.2.toList)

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
  let actual ← column h integer
  let os ← (List.range (← integer).toNat).mapM fun _ => index n
  return examine A w o W actual os

end HubTest

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (out,rest) ← HubTest.parse.run (line.trimAscii.toString.splitOn " ")
    if !rest.isEmpty then throw (IO.userError "trailing data")
    IO.println (String.intercalate " " (out.map toString))
