module
public import Reach.Mirror

@[expose] public section

/-! Spin correspondence, signs and face orbits under reflection. -/
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F J K : Type} [DecidableEq F] [DecidableEq K]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    {R : Panel p d r L} {S : Panel q c s A} {b : Bool} {u : E → J}
namespace Mirror
variable (m : Mirror R S u b)
include m

theorem cross {x : Dart E} (o : R.live x) :
    move S.keep (carry u x) = carry u (move R.keep x) := by
  have a : S.keep (carry u x).1 = R.keep x.1 := m.bit (Panel.present o)
  unfold move; rw [a]
  split <;> rfl

theorem advance {x : Dart E} (o : R.live x) (rev : b = false) :
    spin s S.keep (mapSlot R u b x) = mapSlot R u b (spin r R.keep x) := by
  subst b
  change s (move S.keep (carry u x)) = carry u (r (move R.keep x))
  rw [m.cross o,m.same rfl _ (R.move_kept _ o)]

theorem retract {x : Dart E} (o : R.live x) (rev : b = true) :
    spin s S.keep (mapSlot R u b (spin r R.keep x)) = mapSlot R u b x := by
  subst b
  have t : R.live (spin r R.keep x) := R.page.region.invariant x o
  change s (move S.keep (carry u (move R.keep (spin r R.keep x)))) = carry u (move R.keep x)
  rw [m.cross (R.move_kept _ t),move_move,spin,m.reverse rfl _ (R.move_kept _ o)]

theorem forward_face {x y : Dart E} (a : R.live x)
    (h : Path (Step (spin r R.keep)) x y) :
    S.faceAt (mapSlot R u b x) = S.faceAt (mapSlot R u b y) := by
  induction h with
  | nil => rfl
  | @step v w path e ih =>
    unfold Step at e
    subst w
    have active := (R.page.region.stays (j := R.faceAt x) ⟨a,rfl⟩ path).1
    apply ih.trans
    have act : R.live v := active
    cases b
    · exact face_path S.page.region.rot S.page.region.classify S.page.region.labels
        (Path.edge (m.advance act rfl))
    · exact (face_path S.page.region.rot S.page.region.classify S.page.region.labels
        (Path.edge (m.retract act rfl))).symm

theorem reverse_face {x : Dart E} {v : Dart J} (a : R.live x)
    (h : Path (Step (spin s S.keep)) (mapSlot R u b x) v) :
    ∃ y, R.live y ∧ mapSlot R u b y = v ∧ R.faceAt x = R.faceAt y := by
  induction h with
  | nil => exact ⟨_,a,rfl,rfl⟩
  | @step v w path e ih =>
    obtain ⟨z,q,rfl,k⟩ := ih
    have q' : S.live w := e ▸ S.page.region.invariant _ (m.image q)
    obtain ⟨y,live,rfl⟩ := m.cover q'
    refine ⟨_,live,rfl,k.trans ?_⟩
    unfold Step at e
    cases b
    · rw [m.advance q rfl] at e
      have r' : spin r R.keep z = y :=
        m.distinct (R.page.region.invariant z q) live e
      exact face_path R.page.region.rot R.page.region.classify R.page.region.labels (Path.edge r')
    · have r' : spin r R.keep y = z :=
        m.distinct (R.page.region.invariant _ live) q
          (spin_inj S.page.region.rot S.keep ((m.retract live rfl).trans e.symm))
      exact (face_path R.page.region.rot R.page.region.classify R.page.region.labels
        (Path.edge r')).symm

variable [DecidableEq E] [DecidableEq J]
theorem same_face {x y : Dart E} (a : R.live x) (l : R.live y) :
    S.faceAt (mapSlot R u b x) = S.faceAt (mapSlot R u b y) ↔ R.faceAt x = R.faceAt y := by
  constructor
  · intro eq
    have w := S.page.region.follow (j := S.faceAt (mapSlot R u b y))
      ⟨m.image a,eq⟩ ⟨m.image l,rfl⟩
    obtain ⟨z,q,e,f⟩ := m.reverse_face a w
    exact m.distinct q l e ▸ f
  · intro eq
    exact m.forward_face a (R.page.region.follow (j := R.faceAt y) ⟨a,eq⟩ ⟨l,rfl⟩)

end Mirror
end Reach.Tape
