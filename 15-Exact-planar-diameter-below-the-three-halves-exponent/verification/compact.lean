module

public import Diameter.SphereCheck
public meta import Diameter.SphereCheck

public import Diameter.SolveDisk
public meta import Diameter.SolveDisk

@[expose] public section

/-! Test the opened components and distance columns of a closed patch. -/

namespace CompactTest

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

open Diameter.Opening
variable {f k : Nat} {face : Fin h → Fin f}

def sphere (I : Index (Fin n) n) (J : Index (Fin h) h) (K : Index (Fin f) f)
    {root : Fin n} {hgt : Fin n → Nat} (p : SphereCheck.test A I J K face root hgt) :
    A.Sphere face n h f :=
  ⟨by
    simp only [SphereCheck.test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,J.all,
      bne_iff_ne,beq_iff_eq,true_implies] at p
    obtain ⟨⟨⟨⟨_,a⟩,b⟩,c⟩,facts⟩ := p
    have dual := fun d => (facts d).1.1.1
    exact ⟨dual,fun d => (facts d).1.1.2,SphereCheck.orbits a,SphereCheck.orbits b,
      SphereCheck.linked dual c⟩,I,J,K,by
    simp only [SphereCheck.test,Bool.and_eq_true,decide_eq_true_eq] at p
    exact p.1.1.1.1⟩

def baseGraph (S : A.Sphere face n h f) (v : Fin n → Bool) (w : Fin h → Nat) :
    Origin A :=
  ⟨v,fun d => v (A.vertex d) && v (A.End d),fun d => w d,fun d => Int.natCast_nonneg _,
    fun _ e => (Bool.and_eq_true_iff.mp e).1,fun d => by
      simp only [Layout.End,S.dual]; rw [Bool.and_comm]⟩

def artificial (x i : Nat) : Int :=
  match x with
  | 0 => 0
  | 1 => (i*i+2*i)%11
  | 2 => 3+(i*i+2*i)%11
  | _ => 18 - ((i*3+4)%13 : Nat)

def sample {b m : Nat} (c : Cuts b m) : Names.Sheets (Fin 4) m :=
  let a (i : Fin m) : Names.Input (Fin 4) :=
    Names.plain (fun x j => ⟨artificial x.val (c.col i j).val,5⟩) (c.len i)
  (Names.combine (Index.fin 4) c a).out

def showFans {u : Patch A} {o : Origin A} {r : Gallery u face n}
    (S : A.Sphere face n h f) (q : Start.Legal A) (t : Packet r o k) : List Nat :=
  let l := t.l
  if pos : 0 < l.sites.b then
    if cap : l.sites.b < 2^k then
      let width := 1 + (n+h+l.sites.b)%4
      let z := (Cuts.split (Cuts.bins l.place width) pos cap).out
      let book := sample z.c
      if s : 16*(n+h+f+1) < 2^k then
        if w : 4*z.m ≤ 2^k then
          let d := l.diagrams S q.tri q.simple z.d book (100*n+25) 20 (l.ready S s w z.d)
          [width,z.m,d.work] ++ (Index.fin z.m).list.map (fun i => (book i).count) ++
            (Index.fin 4).list.flatMap (fun x =>
              let y := d.out x
              [y.work,y.out.length] ++ y.out.flatMap fun ij => [ij.1,ij.2])
        else [0]
      else [0]
    else [0]
  else []

structure Labels where
  color : Array Nat
  want : Array Nat
  penalty : Nat

def showPeaks {u : Patch A} {o : Origin A} {r : Gallery u face n}
    (S : A.Sphere face n h f) (q : Start.Legal A) (t : Packet r o k)
    (pos : 0 < t.l.sites.b) (W : Nat) (mask : Labels) (roots : r.V t.p → Rope) : List Nat :=
  let l := t.l
  let s := if l.rim.m = l.sites.b then 1+(n+l.rim.m)%2 else 1
  let steps := 1+(l.rim.m+n)%4
  let T := s*steps
  if cap : l.sites.b < 2^k then
    let z := (Cuts.split (Cuts.bins l.place T) pos cap).out
    let w := (Cuts.split (Cuts.bins l.place s) pos cap).out
    let frame : Cuts.Frame z.c w.c := ⟨z.d,w.d,
      Cuts.nested (Cuts.make l.place (s*steps) pos cap).1 (Cuts.make l.place s pos cap).1⟩
    let vs := (l.sectionAt.vertices.ix.list.filter (r.genuine o)).toArray
    if nv : 0 < vs.size then
      let I := Index.fin vs.size
      letI : Inhabited (Fin vs.size) := ⟨⟨0,nv⟩⟩
      let rows (i : Fin vs.size) := roots vs[i.val]
      let a := sample z.c
      let b := (frame.refineAll a).out
      let deck := Cuts.prepare I w.c (l.localNames I w.c rows).out b
      let scale : Cuts.Frame.Scale := ⟨T,steps,4,6*(s+1)*T*W,1+n%3,s+1,s,6*s*T*W,1+(n+1)%2,6*T*T*W⟩
      let D := if (l.sites.b+n)%4 = 0 then vs.size+1 else 1
      let gain := if (n+l.rim.m)%3 = 2 then n*n else 1+(n+l.rim.m)%3
      let bias := if (n+l.rim.m)%3 = 0 then 50*n*(n+h) else 5
      let e : Cuts.Frame.Scene (Fin vs.size) (Fin 4) z.c w.c vs.size l.rim.m :=
        ⟨⟨frame,rows,deck.out,b,⟨gain,(fun x => (↑((x.val*3+2)%9) : Int)-bias),
          (fun x => mask.color[x.val]?.getD 0),(fun _ => 0),mask.penalty⟩,
          (fun i => mask.want[i.val]?.getD 0),(100*n+25)*(n+h+1),k⟩,I,l.place,scale,D,(l.localNames I z.c rows).out,a⟩
      if space : 16*(n+h+f+1) < 2^k then
        if lim : 4*z.m ≤ 2^k then
          let y := l.far S q.tri q.simple e (100*n+25) (l.ready S space lim z.d)
          if 5*Reward.span ((100*n+25)*(n+h+1)) ≥ 2^k then [0] else
          [s,steps,D,y.work] ++ (Index.fin 4).list.flatMap fun x =>
            let t := y.out x
            [signedKey t.out,t.work]
        else [0]
      else [0]
    else [0]
  else [0]

def showRows {u : Patch A} {o : Origin A} {r : Gallery u face n}
    (S : A.Sphere face n h f) (q : Start.Legal A) (t : Packet r o k) (W : Nat) (mask : Labels) : List Nat :=
  let l := t.l
  if pos : 0 < l.sites.b then
    let z := l.strings pos (100*n+25) W
    let vs := l.sectionAt.vertices.ix.list
    [z.work,z.out.1.size] ++ vs.flatMap (fun v =>
      (List.range (2*l.sites.b+1)).map fun j =>
        signedKey ((z.out.2 v).val 0 k j)) ++ showPeaks S q t pos W mask z.out.2
  else []

def showPanel {u : Patch A} {o : Origin A} {r : Gallery u face n}
    (S : A.Sphere face n h f) (q : Start.Legal A) (rows : Nat) (mask : Labels) (t : Packet r o k) : List Nat :=
  let x := t.l
  let ports := x.sites.ix.list
  let vs := x.sectionAt.vertices.ix.list
  let label (y : r.V t.p) := match y.val with
    | .inl z => z.val.val
    | .inr d => n + (u.dart d).val
  [Cycles.code u.p.G.faces t.p,x.rim.m,x.sites.b,vs.length,x.z.changes.length] ++
  x.rim.ix.list.map (fun d => (u.dart d.val).val) ++
  ports.map (fun d => (u.dart d.val).val) ++ vs.map label ++
  (ports.flatMap fun i => vs.map fun y => (x.query i y).out.toNat) ++ showFans S q t ++
  (if rows = 0 then [] else showRows S q t (rows-1) mask)

def display (S : A.Sphere face n h f) (leg : Start.Legal A) (o : Origin A) (cap : space n h f k)
    (rows : Nat) (mask : Labels) (u : Patch A) : List Nat :=
  let t := Compact.make S o u cap
  let q := t.out
  let label (x : Live o u) := (Live.place x).val.val
  let xs := q.vs.ix.list
  let cols := xs.take 5
  showMap u ++ [t.work,xs.length,q.es.length,q.ps.length] ++ xs.map label ++
  q.es.flatMap (fun e => [label e.src,label e.dst,e.cost.toNat]) ++
  q.ps.flatMap (showPanel S leg rows mask) ++ cols.flatMap fun x =>
    let a := (q.toward x).out
    xs.map fun y => (q.read a y).toNat

def splits (k : Nat) : Nat → Patch A → List (Patch A)
  | 0,u => [u]
  | b+1,u =>
    let marks := decide (12 ≤ u.load.out) && decide (b%2 = 0)
    let t := Carve.step (if marks then u.p.h else 0) 0 k u
    match t.out with
    | none => [u]
    | some (l,r) => splits k b l ++ splits k b r

def process : Parser String := do
  let n := (← number)-1
  let h := (← number)-1
  let f := (← number)-1
  let s ← number
  let d ← vec (h+1) incidence
  let w ← vec (n+1) number
  let fuel ← number
  let good ← vec (n+1) number
  let costs ← vec (h+1) number
  let rows ← number
  let mask : Labels := ⟨← vec (n+h+2) number,← vec 4 number,← number⟩
  let A : Layout (Fin (n+1)) (Fin (h+1)) :=
    ⟨fun e => inRange n d[e.val]!.1,fun e => inRange h d[e.val]!.2.1,
      fun e => inRange h d[e.val]!.2.2.1⟩
  let g : Separator.Data _ _ _ (n+1) (h+1) (f+1) :=
    ⟨A,fun e => inRange f d[e.val]!.2.2.2,Index.fin _,Index.fin _,Index.fin _⟩
  let hgt := fun v : Fin (n+1) => w[v.val]!
  if p : SphereCheck.test A g.vertices g.darts g.faces g.face (0 : Fin (n+1)) hgt then
    let bound := (100*(n+1)+25)*(n+h+3)
    let k := Diameter.depth (16*(n+h+f+8)+(h+1)^3+6*Reward.span bound)
    if room : 7*(h+1)+2 < 2^k then
      let q : Start.Legal A := SphereCheck.sound p
      let z := Start.hierarchy A g.vertices g.darts (inRange h s) q [h] 8192 k room
      if cap : 6*(n+1+(h+1)+(f+1)+1) < 2^k then
        let s := sphere g.vertices g.darts g.faces p
        let o := baseGraph s (fun i => good[i.val]! != 0) (fun i => costs[i.val]!)
        let stages := splits k fuel z.out.1
        let results := [stages.length] ++ stages.flatMap (display (k:=k) s q o cap rows mask)
        return String.intercalate " " (results.map toString)
    return "width error"
  return "invalid input"

end CompactTest

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (out,rest) := CompactTest.process.run (line.trimAscii.toString.splitOn " ")
    if !rest.isEmpty then throw (IO.userError "trailing data")
    IO.println out
