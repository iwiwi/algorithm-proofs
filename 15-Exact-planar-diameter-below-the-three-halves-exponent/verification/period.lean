module

public import Diameter.Average.Full

@[expose] public section

/-!
Test exact period detection, asymmetric subdivision, face labels and all
distances from original sources. Use all-source searches for endpoint
distances and for each affine reward query on the expanded graph. The
compact-graph tests exercise the geometric subroutines separately.
-/

namespace PeriodTest

open Diameter Planar.QCircuit Signed Divide

variable {n h : Nat}

def examine (A : Layout (Fin n) (Fin h)) (w : Fin h → Int) (o : Fin n) (W : Nat)
    (faces : Fin h → Nat) : List Int :=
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
  let reward : Reward (Fin n) := Reward.plain s (fun x => -p x)
  let query := (Slots.store I fun x =>
    Meter.highest (fun y => ⟨reward.value (home A y) (dist x y),1⟩) ii.list).out
  let r := (result I p ⟨Slots.atKey I query,0⟩).out
  [r.1,s,t.n] ++ r.2 ++ I.list.map p ++ raw.toList ++
    ii.list.map (fun x => Int.ofNat (home A x).val) ++
    jj.list.flatMap (fun i => [Int.ofNat (ii.key (B.vertex i)).val,
      (jj.key (B.rev i)).val, (jj.key (B.rot i)).val, Int.ofNat (label A faces m i), cost i]) ++
    I.list.flatMap (fun x => ii.list.map (dist x))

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
  return examine A w o W (← column h (do return (← integer).toNat))

end PeriodTest

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (out,rest) ← PeriodTest.parse.run (line.trimAscii.toString.splitOn " ")
    if !rest.isEmpty then throw (IO.userError "trailing data")
    IO.println (String.intercalate " " (out.map toString))
