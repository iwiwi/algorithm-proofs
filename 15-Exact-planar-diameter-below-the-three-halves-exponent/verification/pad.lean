module

public import Diameter.SphereCheck
public meta import Diameter.SphereCheck

public import Diameter.RimRadius
public meta import Diameter.RimRadius

@[expose] public section

/-! Run the dyadic construction on arbitrary loopless plane maps. -/

namespace PadTest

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

open Diameter.Opening
variable {f k : Nat} {face : Fin h → Fin f}

open SphereCheck

def valid (A : Layout (Fin n) (Fin h)) (I : Index (Fin n) n) (J : Index (Fin h) h)
    (K : Index (Fin f) f) (face : Fin h → Fin f) (root : Fin n) (hgt : Fin n → Nat) :=
  decide (2*(n+f) = h+4) && checkOrbits I J A.vertex A.rot &&
    checkOrbits K J face A.next && checkDistance A I J root hgt &&
    J.list.all fun d => A.rev (A.rev d) == d && A.rev d != d &&
      A.vertex d != A.End d

theorem loopless (I : Index (Fin n) n) (J : Index (Fin h) h) (K : Index (Fin f) f)
    {root : Fin n} {hgt : Fin n → Nat} (p : valid A I J K face root hgt) : A.Loopless := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,J.all,
    bne_iff_ne,beq_iff_eq,true_implies] at p
  exact fun d => (p.2 d).2

def sphere (I : Index (Fin n) n) (J : Index (Fin h) h) (K : Index (Fin f) f)
    {root : Fin n} {hgt : Fin n → Nat} (p : valid A I J K face root hgt) :
    A.Sphere face n h f :=
  ⟨by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,J.all,
      bne_iff_ne,beq_iff_eq,true_implies] at p
    obtain ⟨⟨⟨⟨_,a⟩,b⟩,c⟩,facts⟩ := p
    have dual := fun d => (facts d).1.1
    exact ⟨dual,fun d => (facts d).1.2,SphereCheck.orbits a,SphereCheck.orbits b,
      SphereCheck.linked dual c⟩,I,J,K,by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at p
    exact p.1.1.1.1⟩

def display {w : Fin h → Int} {W : Nat} (q : Padded A w W) : List Nat :=
  let vs := q.S.vertices
  let ds := q.S.darts
  let fs := q.S.faces
  let v := Cycles.code vs
  let e := Cycles.code ds
  [q.n,q.h,q.f] ++
  vs.list.flatMap (fun x => [q.height x, (q.o.point x).toNat]) ++
  ds.list.flatMap (fun d => [v (q.G.vertex d),e (q.G.rev d),e (q.G.rot d),
    Cycles.code fs (q.face d),(q.o.arc d).toNat,(q.o.w d).toNat])

def process : Parser String := do
  let n := (← number)-1
  let h := (← number)-1
  let f := (← number)-1
  let s ← number
  let d ← vec (h+1) incidence
  let w ← vec (n+1) number
  let W ← number
  let costs ← vec (h+1) number
  let A : Layout (Fin (n+1)) (Fin (h+1)) :=
    ⟨fun e => inRange n d[e.val]!.1,fun e => inRange h d[e.val]!.2.1,
      fun e => inRange h d[e.val]!.2.2.1⟩
  let g : Separator.Data _ _ _ (n+1) (h+1) (f+1) :=
    ⟨A,fun e => inRange f d[e.val]!.2.2.2,Index.fin _,Index.fin _,Index.fin _⟩
  let hgt := fun v : Fin (n+1) => w[v.val]!
  if p : valid A g.vertices g.darts g.faces g.face (0 : Fin (n+1)) hgt then
    let k := Diameter.depth (64*(n+h+f+8)+(h+1)^2)
    if space : h+1+Padding.Record.grid (h+1) k+(f+1) ≤ 2^k then
      let S := sphere g.vertices g.darts g.faces p
      let u := loopless g.vertices g.darts g.faces p
      let arc (d : Fin (h+1)) : Int := (min W costs[d.val]! : Nat)
      let z := Padded.make S u (inRange h s) (w:=arc) (W:=W)
        (fun _ => Int.natCast_nonneg _) (fun d => Int.ofNat_le.mpr (Nat.min_le_left W costs[d.val]!))
        (k:=k) space
      return String.intercalate " " ((z.work :: display z.out).map toString)
    return "width error"
  return "invalid input"

end PadTest

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (out,rest) := PadTest.process.run (line.trimAscii.toString.splitOn " ")
    if !rest.isEmpty then throw (IO.userError "trailing data")
    IO.println out
