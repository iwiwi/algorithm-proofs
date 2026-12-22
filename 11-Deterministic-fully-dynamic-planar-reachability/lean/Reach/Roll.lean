module
public import Reach.Restore

@[expose] public section

/-! An old component with nothing clean in common needs no edge
renaming into the new one. In particular the latter may have no edges. -/
namespace Reach.Thirds
open Flux Tape
variable {V Y E J : Type} {p : Ends V E} {q : Ends Y J}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {M : Signal (Dart E)} {N : Signal (Dart J)}
    {j : Point V E → Nat} {k : Point Y J → Nat} {u : E → J}
    {v : V} {w : Y} {b : Bool} {x : Dart E}

variable {D C : PredV Nat} {F K : Type} [DecidableEq F] [DecidableEq K]
    {d : Ends F E} {c : Ends K J} {L : List E} {A : List J} {B W : Nat}
    {R : Panel (numberedEdges p j) (side d) (rot r) (rails L)}
    [DecidableEq J] {t : Signal Y} {z : Signal V}

theorem other_component (h : Archive (arrows p j M) B W R)
    {l : Layout} (part : l.Partition) (names : l.area = tags j z)
    (model : h.layout = l.maps (inflate p j)) (flags : tracks p j D C)
    (gone : ∀ x, VertexTree.labels q k t (j x) = true → D (tag j (owner p x))) :
    Welcome q c s A N k t B W l.archive h.bank D C := by
  constructor
  · apply h.unused
    intro x m
    rw [Panel.openSet,← h.layout_area,model,Layout.maps_area] at m
    obtain ⟨y,rfl,_⟩ := inflate_on.mp m
    exact fun a => (flags _).mpr (gone _ a)
  rintro g ⟨f,m⟩ e
  obtain ⟨a,x,o⟩ := part.domains _ m
  have y := a _ o
  rw [names] at y
  obtain ⟨v,rfl,_⟩ := tag_on.mp y
  obtain ⟨w,n,z⟩ := tag_on.mp (e _ o)
  apply False.elim
  apply f _ o
  apply gone (.inl v)
  classical
  rw [VertexTree.labels,decide_eq_true_eq]
  exact ⟨.inl w,n,z⟩

variable [DecidableEq V] [DecidableEq E] {tree : VertexTree V} {sub : PredV E}

theorem from_tree (h : Archive (arrows p j M) B W R)
    (good : tree.valid p sub) (model : h.layout = tree.expand p j)
    (full : ∃ U : List K, Universe U) (i : Inject j) (new : Inject k) (flags : tracks p j D C)
    (change : (∀ x, VertexTree.labels q k t (j x) = true → D (tag j (owner p x))) ∨
      ∃ u a, parallel p (D ∘ tag j) a ∧
        coincides p q r s M N j k u (D ∘ tag j) a (VertexTree.labels q k t)) :
    Welcome q c s A N k t B W (tree.display j).archive h.bank D C := by
  have part := tree.split i good
  have dom : (tree.display j).area = tags j tree.set := tree.display_area
  have eq := model.trans (tree.as_image i p).symm
  rcases change with g|⟨_,_,f,m⟩
  · exact other_component h part dom eq flags g
  exact from_component h part dom eq full i new flags f m

end Reach.Thirds
