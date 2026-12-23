module

public import Diameter.OriginalSolver

@[expose] public section

/-!
# Taking the maximum and interpreting it as a diameter
-/

namespace Diameter

open Planar.QCircuit Multiple

variable {V D F : Type} {A : Layout V D} {face : D → F} {w : D → Int}
  {n h f : Nat} {δ : V → V → Int} {G : Graph V}

theorem realizes (S : A.Sphere face n h f) (pos : ∀ d, 0 ≤ w d) :
    ∃ δ, Realizes (network A w) δ := by
  apply (reachable S.toValid w).matrix
  rintro x y c ⟨d,_,_,rfl⟩
  exact pos d

theorem criterion (metric : Realizes G δ) (v : Int)
    (all : ∀ z, z ≤ v ↔ ∃ x y, z ≤ δ x y) :
    IsDiameter G (some v) := by
  refine ⟨fun x y => ⟨_,(metric x y).1,(all _).mpr ⟨x,y,Int.le_refl _⟩⟩,?_⟩
  obtain ⟨x,y,t⟩ := (all v).mp (Int.le_refl _)
  have e := Int.le_antisymm t ((all _).mpr ⟨x,y,Int.le_refl _⟩)
  exact ⟨x,y,e.symm ▸ metric x y⟩

end Diameter
