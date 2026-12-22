module
public import Reach.Corners

@[expose] public section

/-! Construction of breadth-first levels and of a representative map on
the horizontal edges at selected levels. -/
namespace Reach.Portal

variable {V : Type} {D : Rel V} {r x y : V}

inductive Distance (D : Rel V) (r : V) : V → Nat → Prop where
  | nil : Distance D r r 0
  | step {x y k} : Distance D r x k → D x y → Distance D r y (k+1)

theorem has_length (r : Path D x y) : ∃ k, Distance D x y k := by
  induction r with
  | nil => exact ⟨_,.nil⟩
  | step _ e ih =>
    obtain ⟨k,t⟩ := ih
    exact ⟨_,t.step e⟩

theorem levels (sym : Undir D) (rooted : ∀ x, Path D r x) : ∃ d, Levels D r d := by
  have reach (x) : ∃ k, Distance D r x k ∧ ∀ t, Distance D r x t → k ≤ t := by
    obtain ⟨t,l⟩ := has_length (rooted x)
    exact Gap.min_witness _ t l
  let d (x : V) := Classical.choose (reach x)
  have spec (x) : Distance D r x (d x) ∧ ∀ t, Distance D r x t → d x ≤ t :=
    Classical.choose_spec (reach x)
  have lip (x y) (e : D x y) : d x ≤ d y + 1 :=
    (spec x).2 _ ((spec y).1.step (sym _ _ e))
  refine ⟨d, Nat.eq_zero_of_le_zero ((spec r).2 0 .nil),?_,?_,lip⟩
  · intro x eq
    have h := (spec x).1
    rw [eq] at h
    cases h
    rfl
  · intro x ne
    have h := (spec x).1
    generalize l : d x = k at h
    cases h with
    | nil => contradiction
    | @step y z j prev edge =>
      have lower := (spec _).2 _ prev
      have upper := lip _ _ (sym _ _ edge)
      exact ⟨y,sym _ _ edge,by omega⟩

structure Reps (D : Rel V) (f : V → V) : Prop where
  fix : ∀ x, f (f x) = f x
  path : ∀ x, Path D x (f x)
  same : ∀ x y, D x y → f x = f y

theorem reps (sym : Undir D) : ∃ f, Reps D f := by
  let f := fun x => Classical.choose (show ∃ y, Path D x y from ⟨x,.nil⟩)
  have witness (x) : Path D x (f x) := Classical.choose_spec (show ∃ y, Path D x y from ⟨x,.nil⟩)
  have eq (x y) (walk : Path D x y) : f x = f y := by
    have e : Path D x = Path D y := by
      funext z
      apply propext
      exact ⟨fun p => (back sym walk).trans p,fun p => walk.trans p⟩
    have chosen : ∀ a b : PredV V, a = b → ∀ (u : ∃ j, a j) (v : ∃ j, b j),
        Classical.choose u = Classical.choose v := by
      rintro a b rfl _ _
      rfl
    exact chosen _ _ e _ _
  exact ⟨f,fun x => (eq _ _ (witness x)).symm,witness,fun _ _ e => eq _ _ (.edge e)⟩

end Reach.Portal

namespace Reach.Flux
open Portal
variable {F E : Type} {d : Ends F E} {L : List E} {a b i R : Nat}
  {level : F → Nat} {f : F → F}

def selected (d : Ends F E) (L : List E) (level : F → Nat) (R i : Nat) :=
  L.filter (fun e => decide (level (d e).1 % R = i ∧ level (d e).1 = level (d e).2))

theorem symmetric (d : Ends F E) (L : List E) : Undir (whole d L) :=
  fun _ _ ⟨e,m,j⟩ => ⟨e,m,j.symm⟩

theorem selection {x y : F} :
    whole d (selected d L level R i) x y ↔
      whole d L x y ∧ level x % R = i ∧ level x = level y := by
  constructor
  · rintro ⟨e,m,j⟩
    obtain ⟨m,k⟩ := List.mem_filter.mp m
    refine ⟨⟨e,m,j⟩,?_⟩
    rcases j with h|h <;> simp [h] at k
    · exact k
    · exact ⟨by rw [←k.2]; exact k.1,k.2.symm⟩
  · rintro ⟨⟨e,m,j⟩,a,b⟩
    refine ⟨e,List.mem_filter.mpr ⟨m,?_⟩,j⟩
    rcases j with h|h <;> simp [h,← b,a]

theorem path_level {x y : F} (r : Path (whole d (selected d L level R i)) x y) :
    level x = level y := by
  induction r with
  | nil => rfl
  | step _ e ih => exact ih.trans (selection.mp e).2.2

theorem setup (g : Reps (whole d (selected d L level R i)) f) :
    (∀ x, level (f x) = level x) ∧
    (∀ x y, f x = f y → Path (fun u v => whole d L u v ∧ f u = f v) x y) ∧
    (∀ u v, whole d L u v → level u % R = i → level u = level v → f u = f v) := by
  refine ⟨fun x => (path_level (g.path x)).symm,?_,
    fun _ _ e m n => g.same _ _ (selection.mpr ⟨e,m,n⟩)⟩
  intro x y eq
  have t := g.path x
  rw [eq] at t
  exact (t.trans (back (symmetric _ _) (g.path y))).expand
    (fun u v e => .edge ⟨(selection.mp e).1,g.same u v e⟩)

end Reach.Flux
