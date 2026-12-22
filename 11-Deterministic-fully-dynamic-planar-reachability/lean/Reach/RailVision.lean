module
public import Reach.RailHomes

@[expose] public section

/-! Forward and backward views of the region come from the same computed atlas. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

theorem reverse_arcs {p : Ends Nat E} (k : Signal E) (D : PredV (Dart E)) :
    Weld.arcs p k (fun x => D (twin x)) = Brush.rev (Weld.arcs p k D) := by
  funext x y; apply propext
  constructor
  · rintro ⟨z,m,v,a,b⟩
    exact ⟨twin z,m,v,b,by rw [twin_twin]; exact a⟩
  rintro ⟨z,m,v,a,b⟩
  exact ⟨twin z,m,by simp only [twin_twin]; exact v,b,by rw [twin_twin]; exact a⟩

noncomputable section
variable {D : PredV (Dart (Rail E))} {f : Signal Nat}
def ground (p : Ends V E) (v : V → Nat) (j : Dart E → Nat)
    (D : PredV (Dart (Rail E))) (S T k i) :=
  Relay.land (graph p v j) (areaOf p v j S T k i) D

theorem plain_eq (D : PredV (Dart (Rail E))) :
    Signs.plain (physical p v j u D S T k i) = ground p v j D S T k i := Weld.plain_direct ..

def active (S T f k i) := Weld.issued f (record S T k i).2.1

variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

theorem vision (h : present S T k i) (D : PredV (Dart (Rail E))) :
    Promote.View (ground p v j D S T k i) (Bay.view (page S T k i)) (loc p v j S T k i) := by
  obtain ⟨_,t⟩ := g.atlas h
  have b (D : PredV (Dart (Rail E))) (z : Bool) := (Weld.drawing t D).ordinary z
  refine ⟨g.fitted h,?_,?_⟩
  · intro z; rw [←plain_eq (u:=u)]; exact b D z
  intro z
  rw [ground,Relay.land,←reverse_arcs]
  change Gap.Facial (ground p v j (fun x => D (twin x)) S T k i) _ _
  rw [←plain_eq (u:=u)]; exact b _ z

omit [DecidableEq E] in
theorem active_ok (q : Weld.Enabled (dart j) D f) :
    Brush.present (active S T f k i) = Relay.cuts (graph p v j)
      (areaOf p v j S T k i) (small p v j S T k i) D := by
  rw [Brush.present,active,Weld.issue g.cards q]
  exact Weld.plain_direct ..
end Base
end

end Reach.Rails
