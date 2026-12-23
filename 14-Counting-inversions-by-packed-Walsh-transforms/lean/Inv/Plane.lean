module

public import Inv.Machine

@[expose] public section

namespace Inv

abbrev Point := Nat × Nat
abbrev Rectangle := Point × Point

/-- Count with multiplicity in a closed axis-aligned rectangle. -/
def inRectangle (ps : List Point) (q : Rectangle) : Nat :=
  (ps.filter fun p =>
    decide (q.1.1 ≤ p.1 ∧ p.1 ≤ q.2.1 ∧ q.1.2 ≤ p.2 ∧ p.2 ≤ q.2.2)).length

namespace RAM

/-- Separate ordinary coordinates. The first two banks contain the lower and
upper x coordinates, the next two contain the lower and upper y coordinates.
Each bank begins with the point coordinates followed by the query endpoints. -/
def planeColumn (ps : List Point) (qs : List Rectangle) (b : Bank) : List Nat :=
  if b.val = 0 then ps.map Prod.fst ++ qs.map (fun q => q.1.1) else
  if b.val = 1 then ps.map Prod.fst ++ qs.map (fun q => q.2.1) else
  if b.val = 2 then ps.map Prod.snd ++ qs.map (fun q => q.1.2) else
  if b.val = 3 then ps.map Prod.snd ++ qs.map (fun q => q.2.2) else []

/-- The four arrays and the point count start at the indicated offset.
The area below them is reserved for the calculation. -/
def planeStart (ps : List Point) (qs : List Rectangle) : Heap :=
  fun b i =>
    let d := 128*(ps.length + qs.length + 1)
    if i < d then 0 else
    if b.val = 4 ∧ i = d then ps.length else (planeColumn ps qs b)[i-d]?.getD 0

end RAM
end Inv
