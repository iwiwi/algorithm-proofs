module

public import Diameter.Signed.Compare

@[expose] public section

/-!
# Rescaling a shortest-path metric, even with nonessential arcs
-/

namespace Diameter.Signed

open Planar.QCircuit Planar.Credit Meter

open Price Analysis Multiple

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f k B W M : Nat}
  {w : Y → Int} {x y : X} {c : Int} {H : Graph X} {δ : X → X → Int}

/-- Residues of shortest distances compose. The costs of unused arcs
need not satisfy the congruence. -/
def Lattice (H : Graph X) (s : Nat) :=
  ∀ u v t a b c, Shortest H u v a → Shortest H v t b → Shortest H u t c →
    (s : Int) ∣ a+b-c

variable {s : Nat} {p : X → Int} {o : X}

theorem exact_price (d : ∀ x, Shortest H x o (p x)) : Feasible H p :=
  fun x y _ e => (d x).2 _ (.step e (d y).1)

open Seeded

def changeCost (A : Layout X Y) (w : Y → Int) (p : X → Int) (i : Y) :=
  w i + p (A.vertex i) - p (A.End i)

theorem changed_net (J : Index Y h) (A : Layout X Y) (w : Y → Int) (p : X → Int) :
    net (Direct.arcs A J (changeCost A w p)) = shift (network A w) p := by
  rw [Direct.presentation]
  funext x y c
  apply propext
  constructor
  · rintro ⟨d,rfl,rfl,rfl⟩
    exact ⟨_,⟨d,rfl,rfl,rfl⟩,rfl⟩
  rintro ⟨_,⟨d,rfl,rfl,rfl⟩,rfl⟩
  exact ⟨d,rfl,rfl,rfl⟩

end Diameter.Signed
