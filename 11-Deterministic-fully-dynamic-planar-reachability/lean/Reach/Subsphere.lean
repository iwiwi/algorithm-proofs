module
public import Reach.Subtree

@[expose] public section

/-! The two subdivisions preserve the finite sphere axioms. A
canonical finite numbering supplies a common physical address range. -/
namespace Reach.Thirds
open Flux Tape
variable {V F E : Type} {p : Ends V E} {d : Ends F E} {L : List E}
    {U : List V} {W : List F} {r : Dart E → Dart E} {t : PredV E}

theorem connected (h : Full p L) (all : ∀ e, e ∈ L) :
    Full (ends p) (rails L) := by
  intro x y
  apply (owners x y (h _ _)).expand
  rintro _ _ ⟨e,_,j⟩
  exact .edge ⟨e,rails_all all _,j⟩

theorem co_connected (h : Full d L) : Full (side d) (rails L) := by
  intro x y
  apply (h x y).expand
  rintro _ _ ⟨e,m,j⟩
  exact .edge ⟨.inr e,(rails_in _ _).mpr m,j⟩

variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

theorem sphere (s : Sphere p d L U W) (ne : simpleEnds p) (all : ∀ e, e ∈ L) :
    Sphere (ends p) (side d) (rails L) (points U L) W := by
  refine ⟨points_all s.vertices s.labels all,s.faces,rails_unique s.labels,
    connected s.connected all,co_connected s.dualConnected,around s.around ne s.labels all,
    around_face s.boundaries,?_⟩
  rw [points_size,rails_size]
  have := s.euler
  omega

def position {X : Type} [DecidableEq X] (l : List X) (x : X) := l.idxOf x

theorem positions {X : Type} [DecidableEq X] {l : List X} (q : Universe l) :
    Inject (position l) ∧ ∀ v, position l v < l.length :=
  ⟨fun {x y} e => Contours.idx_unique (q.all x) (q.all y) e,
    fun v => List.idxOf_lt_length_of_mem (q.all v)⟩

def number (U : List V) (L : List E) := position (points U L)
def range (U : List V) (L : List E) := U.length + 2*L.length

omit [DecidableEq F] in
theorem numbered (H : Universe (points U L)) :
    Inject (number U L) ∧ ∀ v, number U L v < range U L := by
  rw [range,← points_size]
  exact positions H

theorem drawing (s : Sphere p d L U W) (ne : simpleEnds p) (all : ∀ e, e ∈ L)
    (o : Orders p d r) (span : ∀ e, Path (links p t) (p e).1 (p e).2) :
    Drawing (ends p) (side d) (rot r) (rails L) (number U L) (range U L) (tree t) := by
  have q := sphere s ne all
  have h := numbered q.vertices
  exact ⟨⟨_,_,q⟩,orders o,rails_all all,h.1,h.2,covers span⟩

end Reach.Thirds
