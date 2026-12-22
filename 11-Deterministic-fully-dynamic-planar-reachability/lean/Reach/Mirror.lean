module
public import Reach.Recut

@[expose] public section

/-! A clean patch changes no incidence at this cluster, apart
from edge renaming. All of its rotations are unchanged or all
are inverted. The dart conjugacy for face walks also moves to
the opposite endpoint of each retained edge in the inverted case. -/
namespace Reach.Tape
open Flux
variable {E F J K : Type} [DecidableEq F] [DecidableEq K]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    {R : Panel p d r L} {S : Panel q c s A} {b : Bool} {u : E → J}

def carry (u : E → J) (x : Dart E) : Dart J := (u x.1,x.2)
def Panel.touch (R : Panel p d r L) (e : E) := ∃ b, R.live (e,b)
def Panel.faceAt (R : Panel p d r L) (x : Dart E) := site (relabel d R.page.index) x

structure Mirror {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    (R : Panel p d r L) (S : Panel q c s A) (u : E → J) (b : Bool) : Prop where
  area : S.area = R.area
  ends : ∀ e, R.touch e → q (u e) = p e
  inj : ∀ e f, R.touch e → R.touch f → u e = u f → e = f
  onto : ∀ f, S.touch f → ∃ e, R.touch e ∧ u e = f
  same : b = false → ∀ x, R.live x → s (carry u x) = carry u (r x)
  reverse : b = true → ∀ x, R.live x → s (carry u (r x)) = carry u x

def translate (k : Signal E) (u : E → J) (b : Bool) (x : Dart E) :=
  carry u (if b then move k x else x)

theorem Panel.present {x : Dart E} (h : R.live x) : R.touch x.1 := ⟨x.2,h⟩
theorem Panel.present_kept {e : E} (h : R.keep e = true) : R.touch e :=
  ⟨false,R.endpoint h⟩
theorem Panel.move_kept (R : Panel p d r L) (x : Dart E) (h : R.live x) :
    R.live (move R.keep x) := by
  unfold move; split
  · rename_i m; exact R.endpoint m
  · exact h

namespace Mirror
variable (m : Mirror R S u b)
include m

theorem point {x : Dart E} (h : R.live x) :
    site q (carry u x) = site p x := by simp [site,carry,m.ends _ (Panel.present h)]

theorem bit {e : E} (h : R.touch e) : S.keep (u e) = R.keep e := by
  simp [Panel.keep,internal,m.area,m.ends e h]

theorem constant {x : Dart E} (h : R.live x) :
    S.live (carry u x) := by rw [Panel.live,m.point h,m.area]; exact h

theorem surject {y : Dart J} (h : S.live y) :
    ∃ x, R.live x ∧ carry u x = y := by
  obtain ⟨f,i⟩ := y
  obtain ⟨e,a,eq⟩ := m.onto _ (Panel.present h)
  change u e = f at eq
  subst f
  refine ⟨(e,i),?_,rfl⟩
  simpa [Panel.live,site,m.area,m.ends _ a] using h

theorem inject {x y : Dart E} (h : R.live x) (k : R.live y)
    (e : carry u x = carry u y) : x = y :=
  Prod.ext (m.inj _ _ (Panel.present h) (Panel.present k) (congrArg Prod.fst e))
    (congrArg (@Prod.snd J Bool) e)

abbrev mapSlot (R : Panel p d r L) (u : E → J) (b : Bool) := translate R.keep u b

theorem image {x : Dart E} (h : R.live x) : S.live (mapSlot R u b x) := by
  cases b
  · exact m.constant h
  · exact m.constant (R.move_kept _ h)

theorem cover {y : Dart J} (h : S.live y) :
    ∃ x, R.live x ∧ mapSlot R u b x = y := by
  obtain ⟨x,t,rfl⟩ := m.surject h
  cases b
  · exact ⟨_,t,rfl⟩
  · exact ⟨_,R.move_kept _ t,congrArg (carry u) (move_move _ _)⟩

theorem distinct {x y : Dart E} (h : R.live x) (k : R.live y)
    (e : mapSlot R u b x = mapSlot R u b y) : x = y := by
  cases b
  · exact m.inject h k e
  · have q := m.inject (R.move_kept _ h) (R.move_kept _ k) e
    exact (move_move _ _).symm.trans ((congrArg (move R.keep) q).trans (move_move _ _))

theorem edge {x : Dart E} (h : R.live x) :
    (mapSlot R u b x).1 = u x.1 ∧ S.keep (mapSlot R u b x).1 = R.keep x.1 := by
  have a : (mapSlot R u b x).1 = u x.1 := by
    cases b <;> cases e : R.keep x.1 <;> simp [mapSlot,translate,carry,move,twin,e]
  exact ⟨a,a ▸ m.bit (Panel.present h)⟩

end Mirror
end Reach.Tape
