module
public import Reach.RailExpose

@[expose] public section

/-! A directed walk on the center names is exactly a directed walk before subdivision. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}
variable [DecidableEq V] [DecidableEq F]
  {B : List Nat} {a h m l : Nat} {f : Signal Nat} {D : PredV (Dart (Rail E))}

def switched (s : Signal (Dart E)) (z : Dart (Rail E)) := enable s z = true

theorem Base.transmit (g : Base p d r u v j S T L H U W) (s : Signal (Dart E)) (x y : V) :
    Path (overall p v j (switched s)) (center (v x)) (center (v y)) ↔
    Path (graphOf p s) x y := by
  have eq : overall p v j (switched s) = graphOf (graph p v j) (enable s) := by
    rw [g.all_arcs]
    funext a b; apply propext
    exact ⟨fun ⟨z,_,m⟩ => ⟨z,m⟩,fun ⟨z,m⟩ => ⟨z,rfl,m⟩⟩
  rw [eq]
  obtain ⟨_,l⟩ := left_inverse (names g.tower.table.vertex g.tower.table.name) (.inl x)
  exact (((split_edges p s).compose (inject_model l _ _)).iff x y).symm

end Reach.Rails
