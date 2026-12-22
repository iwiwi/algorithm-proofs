module
public import Reach.VertexTree

@[expose] public section

/-! Derive exactly the guide specified by an arbitrary admissible
input tree, for use with the local topology edit count. -/
namespace Reach.Thirds.VertexTree
open Flux Tape
variable {V F E : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    {p : Ends V E} {d : Ends F E} {t : PredV E} {L : List E} {r : Dart E → Dart E}
    {U : List V} {D : List F} {W B : Nat} {j : Point V E → Nat}

omit [DecidableEq F] [DecidableEq E] in
theorem paths (v : VertexTree V) (h : v.valid p t) (all : ∀ e, e ∈ L) :
    induced (ends p) (rails L) (area p v.set) := by
  induction v with
  | leaf x => exact leaf_induced p all x
  | fork a c ih =>
    rw [valid] at h
    exact (subdivide h.1).together (rails_all all) (fun i => ih i (h.2.2 i))

def Prepared (v : VertexTree V) (p : Ends V E) (d : Ends F E) (r : Dart E → Dart E)
    (L : List E) (j : Point V E → Nat) (B W : Nat) :=
  ∃ R : Panel (relabel (ends p) j) (side d) (rot r) (rails L),
    Encodes (p := ends p) (area p v.set) j R ∧ Guide B W R (v.expand p j)

theorem prepare (v : VertexTree V) (h : v.valid p t)
    (s : Sphere p d L U D) (o : Orders p d r) (ne : simpleEnds p)
    (all : ∀ e, e ∈ L) (sub : Cubic p L) (span : ∀ e, Path (links p t) (p e).1 (p e).2)
    (inj : Inject j) (small : ∀ x, j x < B) (leaf : 3 ≤ W) (cap : Width p t W) :
    v.Prepared p d r L j B W := by
  have g : Drawing (ends p) (side d) (rot r) (rails L) j B (tree t) :=
    ⟨⟨_,_,sphere s ne all⟩,orders o,rails_all all,inj,small,covers span⟩
  induction v with
  | leaf x =>
    have start := leaf_induced p all x
    have flat := gradients_map (leaf_flat x ne L) inj
    obtain ⟨R,z⟩ := fabric g ⟨.inl x,by simp [area,owner,unit]⟩ start
      (slots_distinct _ _) (.inr flat)
    refine ⟨R,z,?_⟩
    rw [expand,← exact_area z]
    apply Guide.leaf (z.bounded small) (z.perimeter (boundary (small_cut sub all _ leaf)))
    · rw [Panel.edges,z.keep,single_spokes ne,List.length_map]
      exact sub x
    · rw [Panel.edges,z.keep]; exact flat
  | fork a c ih =>
    rw [valid] at h
    have child := fun i => ih i (h.2.2 i)
    have part := subdivide h.1
    have start := part.together (rails_all all) (fun i => (c i).paths (h.2.2 i) all)
    obtain ⟨R,z⟩ := fabric g part.inhabited start (slots_distinct _ _) (.inl (sparse_lift h.2.1))
    let C := fun i => Classical.choose (child i)
    have eq (i) : Encodes (p := ends p) (area p (c i).set) j (C i) :=
      (Classical.choose_spec (child i)).1
    have ok (i) : Guide B W (C i) ((c i).expand p j) :=
      (Classical.choose_spec (child i)).2
    refine ⟨R,z,?_⟩
    rw [expand,← exact_area z]
    exact .fork (z.bounded small) (z.perimeter (boundary (cap _ h.2.1)))
      (part.unite z eq) ok

end Reach.Thirds.VertexTree
