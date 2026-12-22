module
public import Reach.Edits

@[expose] public section

/-! Charge a batch of support edits in terms of the unexpanded
vertices, with all names computed by local slots. -/
namespace Reach.Naming
open Flux Tape Thirds
variable {V Y E J : Type} {p : Ends V E} {q : Ends Y J}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {M : Signal (Dart E)} {N : Signal (Dart J)}
    {a : V → Nat} {b : Y → Nat} {x : Dart E} {y : Dart J}

variable {F K : Type} [DecidableEq V] [DecidableEq E] [DecidableEq J]
    [DecidableEq F] [DecidableEq K] {d : Ends F E} {c : Ends K J} {L : List E} {A : List J}
    {D : PredV Nat} {g : Dart E → Nat} {h : Dart J → Nat} {t : Signal V}
    {B W : Nat} {tree : VertexTree V} {sub : PredV E}

theorem Edit.importTree (e : Edit p q r s M N a b D t)
    (i : Inject a) (j : Inject b) (sp : sorted p a) (sq : sorted q b)
    (sm : Ports.Simple q) (z : Assigned p g) (y : Assigned q h)
    (stable : respects p q a b g h) (connected : Full p L)
    {R : Panel (numberedEdges p (point p a g)) (side d) (rot r) (rails L)}
    (old : Archive (arrows p (point p a g) M) B W R) (valid : tree.valid p sub)
    (model : old.layout = tree.expand p (point p a g))
    (full : ∃ U : List K, Universe U) :
    Welcome q c s A N (point q b h) ones B W (tree.display (point p a g)).archive old.bank
      (centers D) (physical (centers D)) := by
  apply from_tree old valid model full (point_inj i z) (point_inj j y) (ownership z _ _)
  rcases e.rename j sm connected with all|⟨u,n⟩
  · left
    intro x m
    obtain ⟨w,l⟩ := common z y (v := owner p x) (a := a) (b := b) ⟨x,rfl,m⟩
    exact (center _ _).mpr (all _ _ l)
  exact .inr ⟨u,t,e.coincident j sp sq z y n stable⟩

abbrev byName (p : Ends V E) (a : V → Nat) := rev p (orderBit p a)
abbrev byOrder (p : Ends V E) (a : V → Nat) (r : Dart E → Dart E) := reord r (orderBit p a)
abbrev bySide (p : Ends V E) (a : V → Nat) (d : Ends F E) := rev d (orderBit p a)
abbrev byDir (p : Ends V E) (a : V → Nat) (M : Signal (Dart E)) := flags M (orderBit p a)
abbrev byPoint (p : Ends V E) (a : V → Nat) (g : Dart E → Nat) :=
  point (byName p a) a (g ∘ remap (orderBit p a))

theorem Edit.welcome (e : Edit p q r s M N a b D t)
    (i : Inject a) (j : Inject b) (np : simpleEnds p) (nq : simpleEnds q)
    (sm : Ports.Simple q) (z : Assigned p g) (y : Assigned q h)
    (stable : respects p q a b g h) (connected : Full p L)
    {R : Panel (numberedEdges (byName p a) (byPoint p a g)) (side (bySide p a d))
      (rot (byOrder p a r)) (rails L)}
    (old : Archive (arrows (byName p a) (byPoint p a g) (byDir p a M)) B W R)
    (valid : tree.valid (byName p a) sub)
    (model : old.layout = tree.expand (byName p a) (byPoint p a g))
    (full : ∃ U : List K, Universe U) :
    Welcome (byName q b) (bySide q b c) (byOrder q b s) A (byDir q b N) (byPoint q b h)
      ones B W (tree.display (byPoint p a g)).archive old.bank
      (centers D) (physical (centers D)) :=
  (e.transport (orderBit p a) (orderBit q b)).importTree i j (normalize i np)
    (normalize j nq) (simple _ sm) (remap_slots z _) (remap_slots y _)
    (preserves_orientation stable _ _) (Naming.full _ connected) old valid model full

end Reach.Naming
