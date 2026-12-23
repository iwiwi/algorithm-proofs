module

public import Diameter.Problem

@[expose] public section

/-!
# Signed input and the convention for an infinite diameter
-/

namespace Diameter

/-- The largest distance from one specified source is attained. -/
def IsEccentricity {X : Type} (H : Graph X) (x : X) (d : Int) :=
  (∀ y, ∃ c, Walk H x y c ∧ c ≤ d) ∧ ∃ y, Shortest H x y d

/-- A negative tag and empty list report infinity. Otherwise the list
contains every outgoing eccentricity in vertex order. -/
def IsReport {n : Nat} (H : Graph (Fin n)) (d : Int) (xs : List Int) :=
  (d = -1 ∧ xs = [] ∧ IsDiameter H none) ∨
  (0 ≤ d ∧ IsDiameter H (some d) ∧
    ∃ e : Fin n → Int, xs = List.ofFn e ∧ ∀ x, IsEccentricity H x (e x))

namespace Instance

variable {n h f : Nat} (g : Instance n h f)

/-- A reserved length outside the genuine input range. -/
def absent (n : Nat) := n*(n*n)+1

def arcs : Graph (Fin n) := fun x y c =>
  ∃ d, g.cost d ≠ (absent n : Int) ∧
    g.map.vertex (g.map.rev d) = x ∧ g.map.vertex d = y ∧ g.cost d = c

/-- The connected simple support may have either direction missing.
For finite diameter, a common unit divides all metric triangle slacks.
The sum of endpoint round trips over all darts is at most 12 n W
in those units. No unit, walks or potentials are supplied. -/
structure Directed : Prop where
  simple : g.map.Simple
  embedding : h = 0 → n = 1 ∧ f = 1
  sphere : 0 < h → g.map.Valid g.face
  euler : 2*(n+f) = h+4
  bounds : ∀ d, g.cost d = (absent n : Int) ∨ (g.cost d).natAbs ≤ n*n
  small : g.ceiling^Analysis.wider ≤ n
  safe : ∀ x c, Walk g.arcs x x c → 0 ≤ c
  trips : (∀ x y, ∃ c, Walk g.arcs x y c) →
    ∃ δ : Fin n → Fin n → Int, (∀ x y, Shortest g.arcs x y (δ x y)) ∧
      ∃ s : Nat, 0 < s ∧
        (∀ x y z a b c, Shortest g.arcs x y a → Shortest g.arcs y z b →
          Shortest g.arcs x z c → (s : Int) ∣ a+b-c) ∧
        (List.ofFn (fun d : Fin h =>
          (δ (g.map.vertex (g.map.rev d)) (g.map.vertex d) +
            δ (g.map.vertex d) (g.map.vertex (g.map.rev d))).toNat)).sum ≤
          12*n*g.ceiling*s

end Instance
end Diameter
