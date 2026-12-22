module
public import Reach.Directions

@[expose] public section

/-! End-to-end hierarchy theorem for a given binary vertex clustering
on an ordinary finite subcubic map. No surveys, signed certificates,
path answers, voltage assignments or level arenas are input. -/
namespace Reach.Thirds
open Flux Tape Archive Contours
variable {V F E : Type} {p : Ends V E} {d : Ends F E} {L : List E}
    {U : List V} {D : List F} {r : Dart E → Dart E}
    {W N H : Nat} {t : PredV E}

theorem left_inverse {X : Type} {j : X → Nat} (inj : Inject j) (q : X) :
    ∃ back : Nat → X, ∀ x, back (j x) = x := by
  classical
  let f := fun z => if h : ∃ x, j x = z then Classical.choose h else q
  refine ⟨f,fun x => ?_⟩
  have h : ∃ y, j y = j x := ⟨x,rfl⟩
  exact (dite_eq_left h).trans (inj (Classical.choose_spec h))

variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
abbrev Pins (p : Ends V E) (U : List V) (L : List E) :=
  relabel (ends p) (number U L)
abbrev Ref (U : List V) (L : List E) (x : V) := number U L (.inl x)

omit [DecidableEq V] [DecidableEq E] in
theorem root_model {j : Point V E → Nat} (inj : Inject j)
    (R : Panel (relabel (ends p) j) (side d) (rot r) (rails L))
    (h : Encodes (p := ends p) (area p ones) j R)
    (dir : Signal (Dart E)) (v : V) :
    ∃ f, Expansion (graphOf p dir)
      (R.relation (atEdge (relabel (ends p) j) (enable dir))) (j ∘ Sum.inl) f := by
  have all : ∀ e, R.keep e = true := by rw [h.keep]; exact fun _ => rfl
  have eq : R.relation (atEdge (relabel (ends p) j) (enable dir)) =
      graphOf (relabel (ends p) j) (enable dir) := by
    rw [← graph_join]
    funext x y
    apply propext
    exact ⟨fun ⟨e,_,k⟩ => ⟨e,k⟩,fun ⟨e,k⟩ => ⟨e,all e,k⟩⟩
  rw [eq]
  obtain ⟨back,u⟩ := left_inverse inj (.inl v)
  exact ⟨_,(split_edges p dir).compose (inject_model u _ _)⟩

def storageMax (H W m : Nat) := (H+1)*((rate W+1)*(6*m))

def Certified (p : Ends V E) (d : Ends F E) (r : Dart E → Dart E)
    (U : List V) (L : List E) (dir : Signal (Dart E)) (W H : Nat) :=
  ∃ (R : Panel (Pins p U L) (side d) (rot r) (rails L))
    (h : Archive (atEdge (Pins p U L) (enable dir)) (range U L) W R),
    h.height = H ∧ h.nodes + 1 = 2*U.length ∧ h.payload ≤ storageMax H W L.length ∧
    ∀ x y,
      let s := source (Pins p U L) (enable dir)
      h.service s (Ref U L x) (Ref U L y) ≤ serviceMax H W ∧
      (h.evaluate s (Ref U L x) (Ref U L y) = true ↔ Path (graphOf p dir) x y)

theorem certify (s : Sphere p d L U D) (o : Orders p d r) (ne : simpleEnds p)
    (all : ∀ e, e ∈ L) (sub : Cubic p L)
    (span : ∀ e, Path (links p t) (p e).1 (p e).2)
    (layers : Clusters p t ones N H) (leaf : 3 ≤ W) (cuts : Width p t W)
    (dir : Signal (Dart E)) : Certified p d r U L dir W H := by
  have g := drawing s ne all o span
  have shape := layers.materialize ne sub all leaf cuts
  let a := source (Pins p U L) (enable dir)
  obtain ⟨R,code,h,count,top⟩ := shape.assemble g a.direction
  obtain ⟨root,_⟩ := s.vertices.root
  obtain ⟨f,m⟩ := root_model g.labels R code dir root
  have live (v : V) : R.openSet (Ref U L v) := code.tag (.inl v)
  have n : U.length = N := by
    have same : U.filter ones = U := List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [← layers.leaves s.vertices,same]
  refine ⟨R,h,top,?_,?_,?_⟩
  · rw [h.nodes_le,count,n]
  · rw [storageMax,← top,show 6*L.length = 2*(rails L).length by rw [rails_size]; omega]
    exact h.space
  · intro x y
    rw [← top]
    exact h.serve a m live x y

end Reach.Thirds
