module

public import Diameter.Signed.Problem

@[expose] public section

/-!
# A supplied core on the same spherical support
-/

namespace Diameter.Instance

variable {n h f : Nat} (g : Instance n h f)

/-- The second cost column may omit directions that exist in g. -/
def core (w : Fin h → Int) := {g with cost := w}

/-- The core has the signed round-trip promise. In g any number
of directions incident to vertices in os may be added or shortened. Lengths may still
be negative, provided all closed walks have nonnegative cost.
For finite diameter in g the core must be strongly connected.
The length condition permits one vertex for every size and any
fixed number of vertices for all sufficiently large n. -/
structure Starred (os : List (Fin n)) (w : Fin h → Int) : Prop where
  count : ((((2*(n*(n*n))).log2+3)^(os.length-1))^1048576) ≤ n
  base : (g.core w).Directed
  bounds : ∀ d, g.cost d = (absent n : Int) ∨ (g.cost d).natAbs ≤ n*n
  safe : ∀ x c, Walk g.arcs x x c → 0 ≤ c
  incident : ∀ d, g.cost d = w d ∨
    (g.cost d ≤ w d ∧ ∃ o ∈ os, (g.map.vertex (g.map.rev d) = o ∨ g.map.vertex d = o))
  connected : (∀ x y, ∃ c, Walk g.arcs x y c) →
    ∀ x y, ∃ c, Walk (g.core w).arcs x y c

end Diameter.Instance
