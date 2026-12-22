module
public import Reach.RailSlice
public import Reach.VertexGuide

@[expose] public section

/-! The sphere and face budget of the numerical regions come from the global graph. A singleton has one face by exact gradients. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
structure Base (p : Ends V E) (d : Ends F E) (r : Dart E → Dart E)
    (u : E → Nat) (v : V → Nat) (j : Dart E → Nat) (S : Foil.Sheet) (T : Foil.Tags)
    (L H : List E) (U : List V) (W : List F) : Prop where
  surface : Sphere p d L U W
  order : Orders p d r
  all : ∀ e, e ∈ L
  simple : simpleEnds p
  cubic : Cubic p L
  tower : Tower p r u v j S T H U

variable {R : Bay.Sheet} {o : F → F}

abbrev Site (p : Ends V E) (d : Ends F E) (r : Dart E → Dart E)
    (u : E → Nat) (v : V → Nat) (j : Dart E → Nat) (L : List E)
    (a : Signal V) (o : F → F) (R : Bay.Sheet) :=
  Bay.Atlas (graph p v j) (side d) (rot r) (zone p v j a) (keep p v j a)
    (rails L) o (edge u j) (dart j) R

omit [DecidableEq V] [DecidableEq E] in
theorem diffs (h : Inject v) (q : Inject j) (x y : Dart (Rail E))
    (b : unglued (graph p v j) (zone p v j a) (keep p v j a) x)
    (c : unglued (graph p v j) (zone p v j a) (keep p v j a) y)
    (t : site (graph p v j) x = site (graph p v j) y) : x=y := by
  rw [unglued,at_dart h q,kept h q] at b c
  simp only [graph,relabeled] at t
  exact slots_distinct p a _ _ b c (names h q t)

theorem thin (h : Inject v) (q : Inject j)
    (s : Sphere p d L U W) (ne : simpleEnds p) (all : ∀ e, e ∈ L)
    (g : ∀ e, Path (links p (Pairs.member H)) (p e).1 (p e).2)
    (m : (∃ x, a = unit x) ∨ sparse p (Pairs.member H) a)
    (b : Region (Thirds.ends p) (side d) (rot r) o (area p a)
      (internal (Thirds.ends p) (area p a)) (rails L)) :
    Budget (Bay.marked (graph p v j) (zone p v j a) (keep p v j a) (side d) o) 2 := by
  let c := Thirds.ends p
  let k := internal c (area p a)
  let pins := fun x : pinsOf c (area p a) => x.val
  have h0 : Gates c (area p a) k pins := pinsOf_gates
  suffices Budget (imageOf (anchor (relabel (side d) o) pins)) 2 by
    apply this.sub (Nat.le_refl _)
    rintro _ ⟨x,m,rfl⟩
    rw [unglued,at_dart h q,kept h q] at m
    exact ⟨⟨x,m⟩,rfl⟩
  rcases m with ⟨x,rfl⟩|m
  · obtain ⟨z,_⟩ := s.faces.root
    refine ⟨[o z],by simp,?_⟩
    rintro _ ⟨x',rfl⟩
    rw [anchor,relabeled,List.mem_singleton]
    exact all_same b (leaf_flat x ne L) (co_connected s.dualConnected) _ z
  exact at_most (sphere s ne all) (rails_all all) b.classify h0
    (fun _ _ => rails_all all _) (fun _ _ => Thirds.covers g _) (sparse_lift m)

end Reach.Rails
