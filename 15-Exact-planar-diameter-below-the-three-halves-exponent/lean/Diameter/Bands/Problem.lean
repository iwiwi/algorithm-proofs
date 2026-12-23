module

public import Diameter.Signed.Problem

@[expose] public section

/-!
# A list of changes of scale

A triple (p,r,b) narrows the spacing p to r, leaving an offset
between −b and b unchanged. Only shortest distances have to lie
in the indicated intervals. The empty list leaves every value fixed.
-/

namespace Diameter

abbrev Scales := List (Int × Int × Int)

def Aligned : Scales → Int → Int → Prop
  | [], x, y => x = y
  | (p,r,b)::ss, x, y => ∃ k e : Int, -b ≤ e ∧ e ≤ b ∧
      x = p*k+e ∧ Aligned ss (r*k+e) y

namespace Instance

variable {n h f : Nat} (g : Instance n h f)

/-- At most logarithmically many triples are supplied. When the
diameter is finite, narrowing all distances as specified must give
a table satisfying the divisibility and round-trip bounds. Neither
table nor the divisor is supplied. -/
structure Banded (ss : Scales) : Prop where
  simple : g.map.Simple
  embedding : h = 0 → n = 1 ∧ f = 1
  sphere : 0 < h → g.map.Valid g.face
  euler : 2*(n+f) = h+4
  bounds : ∀ d, g.cost d = (absent n : Int) ∨ (g.cost d).natAbs ≤ n*n
  small : g.ceiling^Analysis.wider ≤ n
  safe : ∀ x c, Walk g.arcs x x c → 0 ≤ c
  count : ss.length ≤ n.log2+1
  scales : ∀ t ∈ ss, 0 ≤ t.2.2 ∧ 3*t.2.2 < t.2.1 ∧ t.2.1 ≤ t.1 ∧
    t.1 ≤ (↑(n*(n*n)) : Int)
  trips : (∀ x y, ∃ c, Walk g.arcs x y c) →
    ∃ δ σ : Fin n → Fin n → Int,
      (∀ x y, Shortest g.arcs x y (δ x y)) ∧
      (∀ x y, Aligned ss (δ x y) (σ x y)) ∧
      ∃ s : Nat, 0 < s ∧
        (∀ x y z, (s : Int) ∣ σ x y+σ y z-σ x z) ∧
        (List.ofFn (fun d : Fin h =>
          (σ (g.map.vertex (g.map.rev d)) (g.map.vertex d) +
            σ (g.map.vertex d) (g.map.vertex (g.map.rev d))).toNat)).sum ≤
          12*n*g.ceiling*s

end Instance
end Diameter
