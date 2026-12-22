module
public import Reach.FreeJoin

@[expose] public section

/-! Label the upper arborescence with actual original edges. Contractions
lose one incoming label. There is no need to reselect an entire tree. -/
namespace Reach.Tag
open Flux Portal

variable {V E : Type} {d : Ends V E} {L : List E} {r : V} {f : V → V}
    {on : PredV V} {A : Rel V} {rank : V → Nat} {tag : V × V → E}

def lift (d : Ends V E) (f : V → V) : Ends V E :=
  fun e => (f (d e).1,f (d e).2)

def listed (A : Rel V) (tag : V × V → E) (e : E) :=
  ∃ x y, A x y ∧ tag (x,y) = e

def Valid (d : Ends V E) (L : List E) (A : Rel V) (f : V → V) (tag : V × V → E) :=
  ∀ x y, A x y → tag (x,y) ∈ L ∧ joins (lift d f) (tag (x,y)) x y

theorem labels [Inhabited E] (q : Quotient (whole d L) A on rank f r) :
    ∃ tag, Valid d L A f tag := by
  classical
  have witness (a b) (h : A a b) : ∃ e, e ∈ L ∧ joins (lift d f) e a b := by
    obtain ⟨x,y,⟨e,m,j⟩,rfl,rfl⟩ := q.behind _ _ h
    refine ⟨e,m,?_⟩
    rcases j with k|k
    · exact .inr (by simp [lift,k])
    · exact .inl (by simp [lift,k])
  let tag := fun a : V × V => if h : A a.1 a.2 then
      Classical.choose (witness _ _ h) else default
  refine ⟨tag,?_⟩
  intro x y h
  simp only [tag,dite_eq_left h]
  exact Classical.choose_spec (witness x y h)

theorem apart (tree : Arbo.Tree A r on rank) (v : Valid d L A f tag)
    {e : E} (m : listed A tag e) : ¬Free.inside d f e := by
  obtain ⟨x,y,h,rfl⟩ := m
  have diff : x ≠ y := Nat.ne_of_lt (tree.strict _ _ h) ∘ congrArg rank
  change (lift d f (tag (x,y))).1 ≠ (lift d f (tag (x,y))).2
  rcases (v _ _ h).2 with eq|eq
  · rw [eq]; exact diff
  · rw [eq]; exact Ne.symm diff

theorem through {e : E} {a b : V} (h : joins (lift d f) e a b) (c : Signal V) :
    delta d (c ∘ f) e = (c a ^^ c b) := delta_pair h c

variable [DecidableEq V]

theorem distinguish (tree : Arbo.Tree A r on rank) (v : Valid d L A f tag)
    {e : E} (m : listed A tag e) :
    ∃ c : Signal V, delta d (c ∘ f) e = true ∧
      ∀ a, listed A tag a → a ≠ e → delta d (c ∘ f) a = false := by
  obtain ⟨x,y,h,rfl⟩ := m
  obtain ⟨c,t⟩ := Arbo.paint tree (unit y)
  refine ⟨c,?_,?_⟩
  · rw [through (v _ _ h).2,t _ _ h]; simp [unit]
  · rintro a ⟨i,j,z,rfl⟩ ne
    have diff : j ≠ y := by
      intro eq
      subst j
      have := tree.unique i x _ z h
      subst i
      contradiction
    rw [through (v _ _ z).2,t _ _ z]; simp [unit,diff]

theorem arc_change {x y u v : V} {e : E}
    (edge : joins (lift d f) e u v) (fresh : v ≠ f y) :
    joins (lift d (newRep f x y)) e (Arbo.rep (f x) (f y) u) v := by
  let g := Arbo.rep (f x) (f y)
  have fixed : g v = v := ite_eq_right fresh
  have eq : lift d (newRep f x y) e = ((g (lift d f e).1),(g (lift d f e).2)) := rfl
  unfold joins
  rw [eq]
  rcases edge with h|h
  · exact Or.inl (by rw [h]; exact congrArg (fun a => (g u,a)) fixed)
  · exact Or.inr (by rw [h]; exact congrArg (fun a => (a,g u)) fixed)

theorem contraction {x y : V} (tree : Arbo.Tree A r on rank)
    (v : Valid d L A f tag)
    (left : on (f x)) (right : on (f y))
    (ne : f x ≠ f y) (low : rank (f x) ≤ rank (f y)) :
    let M := Arbo.contract A (f x) (f y)
    ∃ g, Valid d L M (newRep f x y) g ∧
      (∀ e, listed M g e → listed A tag e) ∧
      Budget (fun e => listed A tag e ∧ ¬listed M g e) 1 := by
  classical
  let M := Arbo.contract A (f x) (f y)
  have ex (u w) (h : M u w) : ∃ z, A z w ∧ Arbo.rep (f x) (f y) z = u := h.2
  let g := fun a : V × V => if h : M a.1 a.2 then
      tag (Classical.choose (ex _ _ h),a.2) else tag a
  have read (u w) (h : M u w) : ∃ z,
      A z w ∧ Arbo.rep (f x) (f y) z = u ∧ g (u,w) = tag (z,w) := by
    obtain ⟨h1,h2⟩ := Classical.choose_spec (ex u w h)
    exact ⟨_,h1,h2,by simp [g,h]⟩
  obtain ⟨a,drop,_⟩ := Arbo.one_loss tree left right ne low
  refine ⟨g,?_,?_,[tag (a,f y)],by simp,?_⟩
  · intro u w h
    obtain ⟨z,j,rfl,k⟩ := read _ _ h
    rw [k]
    exact ⟨(v _ _ j).1,arc_change (v _ _ j).2 h.1⟩
  · rintro e ⟨u,w,h,rfl⟩
    obtain ⟨z,j,_,k⟩ := read _ _ h
    exact ⟨z,w,j,k.symm⟩
  · rintro e ⟨⟨u,w,j,rfl⟩,gone⟩
    by_cases eq : w = f y
    · subst w
      have same := tree.unique _ _ _ j drop
      simp [same]
    · have next : M (Arbo.rep (f x) (f y) u) w := Arbo.keep j eq
      obtain ⟨z,k,_,t⟩ := read _ _ next
      have same := tree.unique _ _ _ k j
      subst z
      exact False.elim (gone ⟨_,_,next,t⟩)

end Reach.Tag
