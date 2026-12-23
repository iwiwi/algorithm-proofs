module

public import Diameter.UniformScales

@[expose] public section

/-!
# Explicit dart lists for direct search and pricing
-/

namespace Diameter.Direct

open Planar.QCircuit Seeded Multiple

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {n h f : Nat} {w : D → Int}

def arcs (A : Layout V D) (J : Index D h) (w : D → Int) :=
  J.list.map (fun d => Edge.mk (A.End d) (A.vertex d) (w d))

theorem presentation (J : Index D h) :
    net (arcs A J w) = network A w := by
  funext x y c
  apply propext
  simp [net,arcs,network,J.all]

end Diameter.Direct
