module
public import Reach.RailLand

@[expose] public section

/-! Every actual hierarchy node admits the certified contour calculations. All witness data outside the sheet are erased. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
  {R C : Foil.Sheet} {o : F → F} {h : Base p d r u v j S T L H U W}

def has (v : V → Nat) (N : Tree Nat) (i : Nat) := ∃ x, partId v N x = i

namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

omit [DecidableEq E] in
theorem at_node (k : Nat) (x : V) :
    induced (Thirds.ends p) (rails L) (area p (atNode v S T k x)) := by
  obtain ⟨B,s,_⟩ := g.tower.stage k
  rw [s.same]
  exact VertexTree.paths _ (s.parts.valid x) g.all

theorem habitat (m : has v (layer S T k) i)
    (s : Class p r u v j (layer S T k) i R) :
    ∃ o, Site p d r u v j L (block v (layer S T k) i) o (slice (layer S T k) R) := by
  obtain ⟨x,rfl⟩ := m
  let a := atNode v S T k x
  have pr := g.tower.table
  have f := sphere g.surface g.simple g.all
  obtain ⟨o,l⟩ := collapse (side d) (rails L) (internal (Thirds.ends p) (area p a))
  have start : ∃ x, area p a x = true := ⟨.inl x,node_iff.mpr rfl⟩
  have reg := make_region f (orders g.order) (rails_all g.all) l start (g.at_node k x)
  have sh : (∃ y, a = unit y) ∨ sparse p (Pairs.member H) a :=
    (g.tower.shape k x).imp_left (fun e => ⟨_,e⟩)
  obtain ⟨z,_⟩ := g.surface.faces.root
  refine ⟨o,expand pr.vertex pr.name pr.edge s,?_,⟨_,f.faces⟩,
    thin pr.vertex pr.name g.surface g.simple g.all (fun _ => g.tower.span _ _) sh reg,
    diffs pr.vertex pr.name⟩
  change Region _ _ _ _ (zone p v j a) (keep p v j a) _
  rw [kept pr.vertex pr.name]
  exact reg.rename (names pr.vertex pr.name) (at_point pr.vertex pr.name a)
    (fun _ t => by obtain ⟨w,rfl,_⟩ := in_zone.mp t; exact ⟨_,rfl⟩) ⟨z⟩

end Base

end Reach.Rails
