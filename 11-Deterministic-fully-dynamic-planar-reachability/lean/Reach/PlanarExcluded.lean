module
public import Reach.PlanarCapture

@[expose] public section

/-! The two obstructions give 21 > 20 and 20 > 18, respectively. -/
namespace Reach.Planarity
open Flux
variable {V F E I : Type} {p : Ends V E} {d : Ends F E} {q : Ends I E}
  {L A B C : List E} {U : List V} {W : List F} {X : List I}
  {e a b : E} {x y : V} {i j : I} {r : Nat}

def five : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def cross : List (Fin 6 × Fin 6) :=
  [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)]

theorem five_pattern : Pattern Wagner.K5 five 3 := by
  refine ⟨?_,by decide,by decide,.inl rfl⟩
  unfold Wagner.K5
  decide

theorem cross_pattern : Pattern Wagner.K33 cross 4 := by
  refine ⟨?_,by decide,by decide,.inr ⟨rfl,fun x => decide (x.val < 3),by decide⟩⟩
  unfold Wagner.K33
  decide

theorem sphere_allowed [DecidableEq E] [DecidableEq V] [DecidableEq F]
    (s : Sphere p d L U W) (h : Nonempty E) : Wagner.allowed (whole p L) := by
  have f : Universe ([0,1,2,3,4] : List (Fin 5)) :=
    ⟨by decide,by decide,⟨0,by decide⟩⟩
  have g : Universe ([0,1,2,3,4,5] : List (Fin 6)) :=
    ⟨by decide,by decide,⟨0,by decide⟩⟩
  exact ⟨five_pattern.impossible s h f (by decide) (by decide),
    cross_pattern.impossible s h g (by decide) (by decide)⟩

end Reach.Planarity
