module
public import Reach.Involution

@[expose] public section

/-! Use the same abstract marks in the new drawing. Their vertex
labels, incidences, and partition into faces are unchanged. -/
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F J K : Type} [DecidableEq F] [DecidableEq K]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    {R : Panel p d r L} {S : Panel q c s A} {b : Bool} {u : E → J}
namespace Mirror
variable (m : Mirror R S u b)
include m

omit m in
def newPins (R : Panel p d r L) (u : E → J) (b : Bool) := mapSlot R u b ∘ R.port

omit m in
def newTag (R : Panel p d r L) (S : Panel q c s A) (u : E → J) (b : Bool) :=
  anchor (relabel c S.page.index) (newPins R u b)

theorem pin_map (x : R.X) : newPins R u b x = carry u (R.port x) := by
  cases b <;> simp [newPins,mapSlot,translate,move,R.cut]

theorem home_eq : anchor q (newPins R u b) = R.home := by
  funext x
  rw [anchor,m.pin_map]
  exact m.point (R.active x)

theorem inject_home : Inject (anchor q (newPins R u b)) := by
  rw [m.home_eq]
  exact R.page.unique

theorem image_iff {x : Dart E} (a : R.live x) :
    imageOf (newPins R u b) (mapSlot R u b x) ↔ imageOf R.port x := by
  exact ⟨fun ⟨z,t⟩ => ⟨_,m.distinct (R.active z) a t⟩,fun ⟨z,t⟩ =>
    ⟨z,congrArg (mapSlot R u b) t⟩⟩

theorem gates : Gates q S.area S.keep (newPins R u b) := by
  constructor
  · intro x y e
    exact R.page.pins.inj (m.distinct (R.active x) (R.active y) e)
  · intro y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨m.image (R.active x), (m.edge (R.active x)).2.trans (R.cut x)⟩
    · intro k
      obtain ⟨x,a,rfl⟩ := m.cover (show S.live y from k.1)
      exact (m.image_iff a).mpr ((R.page.pins.labels _).mpr ⟨a,(m.edge a).2.symm.trans k.2⟩)

variable [DecidableEq E] [DecidableEq J]
theorem tags (x y : R.X) :
    newTag R S u b x = newTag R S u b y ↔ R.tag x = R.tag y := m.same_face (R.active x) (R.active y)

end Mirror
end Reach.Tape
