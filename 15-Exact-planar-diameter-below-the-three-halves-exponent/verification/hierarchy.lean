module

public import Diameter.SphereCheck
public meta import Diameter.SphereCheck

@[expose] public section

/-! Validate a generated sphere, then inspect the output of repeated splits. -/

namespace HierarchyTest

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

variable {n h : Nat} {A : Layout (Fin n) (Fin h)}

def showMap (u : Patch A) : List Nat :=
  [u.p.n,u.p.h,u.p.f,u.load.out] ++ u.p.G.darts.list.flatMap fun d =>
    [(u.dart d).val,(u.dart (u.p.A.rot d)).val,Cycles.code u.p.G.faces (u.p.face d),
      (u.s.port d).toNat]

def runSplit (k : Nat) : Nat → Patch A → List Nat
  | 0, u => 0 :: showMap u
  | b+1, u =>
    let marks := decide (12 ≤ u.load.out) && decide (b%2 = 0)
    let t := Carve.step (if marks then u.p.h else 0) 0 k u
    match t.out with
    | none => 0 :: showMap u
    | some (l,r) =>
      (marks.toNat+1) :: showMap u ++ runSplit k b l ++ runSplit k b r

def process : Parser String := do
  let n := (← number)-1
  let h := (← number)-1
  let f := (← number)-1
  let s ← number
  let d ← vec (h+1) incidence
  let w ← vec (n+1) number
  let fuel ← number
  let A : Layout (Fin (n+1)) (Fin (h+1)) :=
    ⟨fun e => inRange n d[e.val]!.1,fun e => inRange h d[e.val]!.2.1,
      fun e => inRange h d[e.val]!.2.2.1⟩
  let g : Separator.Data _ _ _ (n+1) (h+1) (f+1) :=
    ⟨A,fun e => inRange f d[e.val]!.2.2.2,Index.fin _,Index.fin _,Index.fin _⟩
  let hgt := fun v : Fin (n+1) => w[v.val]!
  if p : SphereCheck.test A g.vertices g.darts g.faces g.face (0 : Fin (n+1)) hgt then
    let k := depth (8*(h+1)+4)
    if room : 7*(h+1)+2 < 2^k then
      let q : Start.Legal A := SphereCheck.sound p
      let z := Start.hierarchy A g.vertices g.darts (inRange h s) q [h] 8192 k room
      let stages := z.out.2.flatMap Carve.children
      let results := [z.work,stages.length] ++ stages.flatMap showMap ++ runSplit k fuel z.out.1
      return String.intercalate " " (results.map toString)
    return "width error"
  return "invalid input"

end HierarchyTest

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (out,rest) := HierarchyTest.process.run (line.trimAscii.toString.splitOn " ")
    if !rest.isEmpty then throw (IO.userError "trailing data")
    IO.println out
