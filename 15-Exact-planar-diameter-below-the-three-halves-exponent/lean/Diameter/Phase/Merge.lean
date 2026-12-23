module

public import Diameter.Phase.Scores

@[expose] public section

/-!
# Merging a fixed set of five answers per source
-/

namespace Diameter.Phase

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price Average

variable {X : Type} {δ K L : X → X → Int} {p H : X → Int}
    {n : Nat} {P b : Int} {v : Nat → X → Int}

def five (n : Nat) (P b : Int) (H : X → Int)
    (a₀ a₁ a₂ a₃ a₄ : X → Int) (x : X) :=
  let f := fun j u => decode n P b (choose P b (H x) j) u
  max (f 0 (a₀ x)) (max (f 1 (a₁ x)) (max (f 2 (a₂ x)) (max (f 3 (a₃ x)) (f 4 (a₄ x)))))

theorem five_spec (x : X) (z : Int) :
    z ≤ five n P b H (v 0) (v 1) (v 2) (v 3) (v 4) x ↔
      ∃ j ∈ requests, z ≤ decode n P b (choose P b (H x) j) (v j x) := by
  let f := fun t => decode n P b (choose P b (H x) t) (v t x)
  change (z ≤ max (f 0) (max (f 1) (max (f 2) (max (f 3) (f 4))))) ↔
    ∃ j ∈ requests, z ≤ f j
  simp [requests,or_and_right,exists_or]
  omega

variable (t : Aligned δ p P b K L)
    (h : Range δ p n P)
    (co : Profile (rough P K) p H)
    (d : ∀ j ∈ requests, Maxima (short b K L) (colored n P b p H j) (v j))

include t co

/-- Every target is dominated by a target in the short interval.
In particular if it missed the interval, the coarse maximizer works. -/
theorem capture (x y : X) :
    ∃ w, slack δ p x y - p y ≤ slack δ p x w - p w ∧
      ∃ j ∈ requests, color P b (p w) = choose P b (H x) j := by
  have hi (a) : P*K x a - p a ≤ H x :=
    (co x _).mpr ⟨a,Int.le_refl _⟩
  by_cases g : H x - 2*b ≤ P*K x y - p y
  · exact ⟨y,Int.le_refl _,windows t.pos t.gap g (hi y)⟩
  obtain ⟨w,u⟩ := (co x _).mp (Int.le_refl (H x))
  change H x ≤ P*K x w - p w at u
  have := t.pos
  refine ⟨w,?_,windows t.pos t.gap (by omega) (hi w)⟩
  rw [t.direct,t.direct]
  have := t.high x y
  have := t.low x w
  omega

include h d

theorem assemble :
    Profile (slack δ p) p (five n P b H (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  intro x z
  rw [five_spec]
  constructor
  · rintro ⟨i,e,g⟩
    obtain ⟨w,a⟩ := genuine t h (d i e) x
    exact ⟨w,Int.le_trans g a⟩
  rintro ⟨y,l⟩
  obtain ⟨w,q,i,e,g⟩ := capture t co x y
  exact ⟨i,e,Int.le_trans (Int.le_trans l q) (matched t h (d i e) x w g)⟩

end Diameter.Phase
