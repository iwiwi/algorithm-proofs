module

public import RangeMode.AgRangeMode
meta import RangeMode.AgRangeMode

@[expose] public section

/- Supplementary regression data. The shifted guard uses a tiny exponent
and a marker in place of the large branch. The other cases exercise
mathematical definitions of tables used by the direct constructor. -/
open RangeMode RangeMode.RAM RangeMode.AG

def opName : Op → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .rem => "rem"
  | .band => "and"
  | .bor => "or"
  | .bxor => "xor"
  | .shl => "shl"
  | .shr => "shr"

def line : Instr → String
  | .const d x => s!"const {d} {x}"
  | .binary op d a b => s!"{opName op} {d} {a} {b}"
  | .load d a => s!"load {d} {a}"
  | .store a b => s!"store {a} {b}"
  | .branchLE a b j => s!"le {a} {b} {j}"
  | .halt => "halt"

def showMachine (name : String) (p : Program) : IO Unit := do
  IO.println s!"{name} {p.length}"
  for i in p do IO.println (line i)


def printCells (xs : List Nat) := String.intercalate " " (xs.map toString)

def ballot (r s k : Nat) (hs : 0<s) : Balance.Table :=
  ⟨r,s,2,12,hs,fun i j a => ((i+1)*(j+2)*(a+3)+k*(a+i+j))%13⟩

def packed (a : Nat) (ha : 0<a) (h : a≤4) : Sift.Format := ⟨4,2,a,by decide,by decide,ha,h⟩

def exampleAxis : Packet.Base :=
  ⟨0,4,2,fun _ x => x 0,by decide,by decide,fun _ _ => Tensor.coord (by decide)⟩

def main : IO Unit := do
  let mark := Block.single (.const 0 777)
  showMachine "guardBuild" (bySize 5 mark initBuild).program
  showMachine "guardAsk" (bySize 5 mark initAsk).program
  for r in [1:4] do
    for u in [:3] do
      for k in [:6] do
        let p := ballot r (u+1) k (Nat.succ_pos _)
        let x := fun i => (k+i)%4*p.game.c
        for j in [:p.rounds+1] do
          let cells := (List.range (gameLen p)).map (fun i => (gameLog p j i).toNat)
          IO.println s!"G {r} {u+1} {k} {j} {p.game.seed j} {p.game.best x j} {printCells cells}"
  for a in [1:5] do
    if h : 0<a ∧ a≤4 then
      let p := packed a h.1 h.2
      for m in [:256] do
        let xs := (List.range p.n).filter fun i => m.testBit i
        for n in [:xs.length/a+2] do
          if xs.length≤(n+1)*a then
            let y := Sift.Acc.fill p n xs
            let payload := (List.range (n+2)).map fun j => nth y.full j
            IO.println s!"F {a} {m} {n} {y.full.length} {y.last} {printCells payload}"
  let x := fun j : Nat => (7*j:Int)-3
  for k in [:3] do
    for cs in Packet.masks k do
      let d := Tensor.dst (exampleAxis.storage true cs)
      for s in [:k+2] do
        let mask := String.intercalate "" (cs.map fun b => if b then "1" else "0")
        for j in [:d+18] do
          let y := exampleAxis.write s x cs j
          let old := exampleAxis.extended s x cs j
          IO.println s!"P x{mask} {s} {d} {j} {y} {old}"
