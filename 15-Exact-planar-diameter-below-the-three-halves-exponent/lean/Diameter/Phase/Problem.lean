module

public import Diameter.Signed.Problem

@[expose] public section

/-!
# Approximate multiples after changing the vertex potentials
-/

namespace Diameter.Instance

variable {n h f : Nat} (g : Instance n h f)

/-- A total length bound after division by some exact common unit
of the endpoint values on all darts of the underlying support. -/
def Mean (D : Fin n → Fin n → Int) :=
  let v := fun d => (D (g.map.vertex (g.map.rev d)) (g.map.vertex d)).toNat
  ∃ s : Nat, 0 < s ∧ (∀ d, s ∣ v d) ∧
    (List.ofFn v).sum ≤ 12*n*g.ceiling*s

/-- Given a vertex o, a spacing P and a tolerance b, the reduced
distances to be approximated are the triangle slacks with last
vertex o. The promises on the two tables apply only for finite
diameter. No table, potentials or divisors are supplied. -/
structure Phased (o : Fin n) (P b : Nat) : Prop where
  simple : g.map.Simple
  embedding : h = 0 → n = 1 ∧ f = 1
  sphere : 0 < h → g.map.Valid g.face
  euler : 2*(n+f) = h+4
  bounds : ∀ d, g.cost d = (absent n : Int) ∨ (g.cost d).natAbs ≤ n*n
  small : g.ceiling^Analysis.wider ≤ n
  safe : ∀ x c, Walk g.arcs x x c → 0 ≤ c
  spacing : 3*b < P ∧ P ≤ n*(n*n)
  trips : (∀ x y, ∃ c, Walk g.arcs x y c) →
    ∃ δ K E : Fin n → Fin n → Int,
      (∀ x y, Shortest g.arcs x y (δ x y)) ∧
      (∀ x y, δ x y+δ y o-δ x o = (P : Int)*K x y+E x y ∧
        -(b : Int) ≤ E x y ∧ E x y ≤ (b : Int)) ∧
      g.Mean (fun x y => (P : Int)*K x y) ∧
      g.Mean (fun x y => (3*(b : Int)+1)*K x y+E x y)

end Diameter.Instance
