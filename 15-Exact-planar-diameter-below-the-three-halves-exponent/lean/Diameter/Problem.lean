module

public import Diameter.Walk
public import Diameter.Rotation.QCircuit

@[expose] public section

/-!
# Instance format

A nonempty simple connected graph with a spherical rotation system.
The numbered darts are at their heads. Each undirected edge supplies
two opposite darts. The five columns are stored arrays. The last
column may give different costs to the two directions.
-/

namespace Diameter

open Planar.QCircuit

abbrev Analysis.exponent : Nat := 6336
abbrev Analysis.medium : Nat := 1024
abbrev Analysis.wider : Nat := 512

/-- Deterministic worst-case guarantees for one execution.
The inequalities use integer powers to specify the exponents exactly. -/
def Within (n W C t : Nat) : Prop :=
  t^6784 ≤ C*n^10175 ∧
  (W^Analysis.medium ≤ n → t^3328 ≤ C*n^4991) ∧
  (W^Analysis.exponent ≤ n → t^2176 ≤ C*n^3263)

structure Instance (n h f : Nat) where
  map : Layout (Fin n) (Fin h)
  face : Fin h → Fin f
  cost : Fin h → Int
  ceiling : Nat

namespace Instance

variable {n h f : Nat} (g : Instance n h f)

def graph : Graph (Fin n) := fun x y c =>
  ∃ d, g.map.vertex (g.map.rev d) = x ∧ g.map.vertex d = y ∧ g.cost d = c

def plain : Prop := ∀ d, g.cost d = 1

structure Legal : Prop where
  simple : g.map.Simple
  embedding : h = 0 → n = 1 ∧ f = 1
  sphere : 0 < h → g.map.Valid g.face
  euler : 2*(n+f) = h+4
  bounds : ∀ d, 0 ≤ g.cost d ∧ g.cost d ≤ (g.ceiling : Int)
  small : g.ceiling^Analysis.wider ≤ n

end Instance
end Diameter
