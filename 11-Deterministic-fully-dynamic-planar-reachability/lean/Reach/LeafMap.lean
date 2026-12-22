module
public import Reach.Subdrawing

@[expose] public section

/-! A connected acyclic fragment, e.g. a leaf with all of its
bidirectional spokes, has only one boundary circle. -/
namespace Reach.Tape
open Flux Ribbons Words
variable {V F E X : Type} [DecidableEq V] [DecidableEq F] [DecidableEq E]
    {p : Ends V E} {d : Ends F E} {k : Signal E} {r : Dart E → Dart E}
    {a : Signal V} {L : List E} {i : F → F}

def exactGradients (p : Ends V E) (L : List E) :=
  ∀ e, e ∈ L → ∃ c, ∀ f, f ∈ L → delta p c f = unit e f

omit [DecidableEq F] in
theorem forest_gradients {b : List E} (h : Forest p b) (eq : L.Perm b) :
    exactGradients p L := by
  obtain ⟨q,w,rfl⟩ := h
  intro e _
  obtain ⟨c,t⟩ := potential w (unit e)
  exact ⟨c,fun f m => t _ (eq.subset m)⟩

omit [DecidableEq F] in
theorem spokes (leaf : ∀ e, e ∈ L → ∃ v, (p e).1 ≠ (p e).2 ∧
    meets p e v ∧ ∀ f, f ∈ L → meets p f v → f = e) :
    exactGradients p L := by
  intro e h
  obtain ⟨v,ne,hit,only⟩ := leaf e h
  refine ⟨unit v,?_⟩
  intro f m
  by_cases t : f = e
  · subst f
    rcases hit with rfl|rfl <;> simp [delta,unit,ne,Ne.symm ne]
  · have miss : ¬meets p f v := fun r => t (only f m r)
    simp [meets] at miss
    simp [delta,unit,t,Ne.symm miss.1,Ne.symm miss.2]

theorem all_same (o : Region p d r i a k L) (acyclic : exactGradients p (L.filter k))
    (full : Full d L) (f g : F) : i f = i g := by
  have same (e) (m : e ∈ L) : i (d e).1 = i (d e).2 := by
    cases eq : k e
    · exact o.classify.along _ m eq
    have u := List.mem_filter.mpr ⟨m,eq⟩
    obtain ⟨c,t⟩ := acyclic _ u
    have off : column (relabel d i) e = zero := by
      rw [← pulse _ o.plane.distinct u,← congruent _ t]
      exact o.plane.rotation.switch _
    have h := congrFun off (i (d e).1)
    simp [column,plus,unit,zero,relabel] at h
    exact of_decide_eq_true h
  induction full f g with
  | nil => rfl
  | step _ j ih =>
    obtain ⟨e,m,hit⟩ := j
    have h := same e m
    apply ih.trans
    rcases hit with hit|hit <;> rw [hit] at h
    · exact h
    · exact h.symm

variable {P : Ends Nat E} {b : Signal Nat} {u : X → Dart E}

theorem trivial (s : Survey P d r L b k u) (flat : exactGradients P (L.filter k))
    (full : Full d L) : s.two = false := by
  cases e : s.two with
  | false => rfl
  | true =>
    obtain ⟨x,h⟩ := s.choice.pair e false
    obtain ⟨y,t⟩ := s.choice.pair e true
    apply False.elim (s.choice.distinct e ?_)
    rw [← h,← t,anchor,anchor,relabeled,relabeled]
    exact all_same s.region flat full _ _

theorem star_record (s : Survey P d r L b k u) (flat : exactGradients P (L.filter k))
    (full : Full d L) {D : Rel Nat} {base : Nat}
    (real : InGraph D P (L.filter k)) (space : ∀ x, imageOf (anchor P u) x → x < base) :
    Built P (s.record D base) :=
  s.leaf (trivial s flat full) real space

end Reach.Tape
