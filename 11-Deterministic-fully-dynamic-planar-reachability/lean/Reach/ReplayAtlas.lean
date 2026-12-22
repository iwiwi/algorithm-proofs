module
public import Reach.ReplayParity

@[expose] public section

/-! Small-input evaluator with a shared rank directory. It returns exactly the two tables of the unrestricted static embedding routine. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open DF LR

def info (A : State) (E : Wave.Arcs) : Solution :=
  let L := tableE A E
  let R := rows (tableB A E) L
  let S := labels R L
  (S,R.map fun a => (name a.1.1,rankKey S a))

theorem info_key (A : State) (E : Wave.Arcs) :
    (info A E).2 = (answers A E).2 := by
  simp only [info,answers,solution,solveRows,rankKey,labels_eq]

theorem info_sign (A : State) (E : Wave.Arcs) :
    Hub.sign (info A E).1 = Hub.sign (answers A E).1 := by
  simp only [info,answers,solution,solveRows,labels_eq]

def later (A : State) (E : Wave.Arcs) (W : List Nat) (D : Tree Key) :=
  let q := (E.filter (isBranch A)).map (tagged A D)
  visit ((Radix.sort q).map Prod.snd).reverse ((DF.start A W).map real)

def ranks (A : State) (E : Wave.Arcs) (W : List Nat) : Rank :=
  let z := info A E
  let B := later A E W (table z.2)
  let D := stems A E
  clockRank A B z.1 D

theorem ranks_eq (A : State) (E : Wave.Arcs) (W : List Nat) :
    ranks A E W = times A E (again A E W) := by
  funext x y
  simp only [ranks,times,clockRank,info_key,info_sign]
  rfl

def atlas (E : Wave.Arcs) (W : List Nat) : Atlas :=
  let A := visit E W
  let T := search E (sources A W)
  let k := ranks A E W
  let C := circles E T k
  (T,rotations A E (readNext T k C))

theorem atlas_eq (E : Wave.Arcs) (W : List Nat) : atlas E W = DF.atlas E W := by
  simp only [atlas,search_eq,ranks_eq]
  rfl

end Reach.Replay
