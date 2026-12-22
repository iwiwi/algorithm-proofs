module
public import Reach.LocalPatch

@[expose] public section

/-! A single remembered non-involutive star determines whether the
list view should be reversed. With no such star both views work. -/
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F J K : Type} [DecidableEq F] [DecidableEq K]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    {R : Panel p d r L} {S : Panel q c s A} {b : Bool} {u : E → J}

def witness (R : Panel p d r L) (o : Option (Dart E)) :=
  match o with
  | some x => R.live x ∧ r (r x) ≠ x
  | none => ∀ x, R.live x → r (r x) = x

theorem choose_witness (R : Panel p d r L) : ∃ x, witness R x := by
  by_cases yes : ∃ x, R.live x ∧ r (r x) ≠ x
  · obtain ⟨x,t⟩ := yes; exact ⟨some x,t⟩
  · exact ⟨none,fun x h => Classical.byContradiction (fun k => yes ⟨x,h,k⟩)⟩

theorem pick_child {C : Bool → Panel p d r L} (z : Union R C)
    {o : Bool → Option (Dart E)} (w : ∀ i, witness (C i) (o i)) :
    witness R ((o false).or (o true)) := by
  have a := w false
  have g := w true
  cases l : o false with
  | some x => rw [l] at a; exact ⟨z.enlarge (i := false) a.1,a.2⟩
  | none =>
    rw [l] at a
    cases t : o true with
    | some y => rw [t] at g; exact ⟨z.enlarge (i := true) g.1,g.2⟩
    | none =>
      rw [t] at g
      intro x h
      obtain ⟨i,m⟩ := (z.all _).mp h
      cases i
      · exact a x m
      · exact g x m

def test [DecidableEq J] (r : Dart E → Dart E) (s : Dart J → Dart J) (u : E → J) :
    Option (Dart E) → Bool
  | none => false
  | some x => decide (s (carry u x) ≠ carry u (r x))

namespace Mirror
variable (m : Mirror R S u b)
include m

theorem observed [DecidableEq J] {o : Option (Dart E)} (mark : witness R o) :
    Mirror R S u (test r s u o) := by
  have live (x : Dart E) (k : R.live x) : R.live (r x) := by
    rw [Panel.live,R.page.region.rot.tail]
    exact k
  cases o with
  | some x =>
    have h : R.live x ∧ r (r x) ≠ x := mark
    cases b
    · rw [test,decide_eq_false (fun k => k (m.same rfl x h.1))]
      exact m
    · have ne : s (carry u x) ≠ carry u (r x) := by
        intro eq
        have k := (m.reverse rfl _ (live _ h.1)).trans eq.symm
        exact h.2 (m.inject (live _ (live _ h.1)) h.1 (S.page.region.rot.perm k))
      rw [test,decide_eq_true ne]
      exact m
  | none =>
    have a : ∀ x, R.live x → r (r x) = x := mark
    refine ⟨m.area,m.ends,m.inj,m.onto,?_,fun f => (Bool.false_ne_true f).elim⟩
    intro _ x k
    cases b
    · exact m.same rfl _ k
    · have h := m.reverse rfl _ (live x k)
      rw [a x k] at h
      exact h

end Mirror
end Reach.Tape
