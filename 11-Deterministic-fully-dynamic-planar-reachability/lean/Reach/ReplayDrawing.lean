module
public import Reach.ReplayAtlas

@[expose] public section

/-! Input to the regression evaluator is just a vertex count and a list of directed pairs. For each legal source, the computed augmented arcs and all numeric rows are exactly the phase inputs. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open DF Process

def cycleTable (A : State) (E : Arcs) (T : Tree Nat) (k : Rank) :=
  let C := circles E T k
  rotations A E (readNext T k C)

def projection (E : Arcs) (W : List Nat) : Tree DF.Call :=
  let A := visit E W
  let z := info A E
  let B := later A E W (table z.2)
  let T := search E (sources A W)
  cycleTable A E T (clockRank A B z.1 (stems A E))

theorem projection_eq (E : Arcs) (W : List Nat) :
    projection E W = (DF.atlas E W).2 := by rw [←atlas_eq]; rfl

def links (n : Nat) (A : Arcs) : Arcs :=
  let E := sym A
  let W := List.range n
  let T := search E (sources (visit E W) W)
  let U := (List.range (n+1)).filter fun x => decide ((if x < n then owner T x else x) = x)
  (sym (A ++ U.map fun x => (x,n+1))).filter proper

theorem links_eq (g : Source) : links g.n g.raw = Apex.augmented g := by
  simp only [links,search_eq]
  rfl

def sheet (n : Nat) (E : Arcs) : Foil.Sheet :=
  let P := projection E (List.range (n+2))
  let S := Wheel.draw (Wheel.needles P E)
  let D := Apex.index S
  (uniques (Foil.numbers S)).map (fun x => (D.get x).getD (0,0,0,0,0,0))

theorem sheet_eq (g : Source) : sheet g.n (links g.n g.raw) = Apex.rows g := by
  simp only [sheet,links_eq,projection_eq]
  rfl

def dual (S : Foil.Sheet) :=
  let D := search (Foil.turns S) ((Foil.numbers S).map (fun x => (x,x)))
  S.map (Foil.dual D)

theorem dual_eq (S : Foil.Sheet) : dual S = Foil.graph S := by
  simp only [dual,search_eq]; rfl

def marks (S : Foil.Sheet) (R : Nat) : Foil.Tags :=
  let G := dual S
  Foil.collect G (Foil.mark G R)

theorem marks_eq (S : Foil.Sheet) (R : Nat) : marks S R = Foil.tags S R := by
  simp only [marks,dual_eq]; rfl

end Reach.Replay
