module
public import Reach.FaceGauge

@[expose] public section

/-! One of the two sides is a single face with no other edges. -/
namespace Reach.Rigidity
open Wagner Flux Tape Model
variable {n : Nat} {G : Graph n}

variable (d w : Drawing G) {f : d.X} {h : d.X → Bool}

theorem Transfer.shade (t : Transfer d w f h) : Shade d f h := by
  have edge (z) (l : ¬arc d f z) : h z = h (d.s.t z) :=
    Classical.byContradiction fun ne => l ((t.jump _).mp ne)
  refine ⟨edge,?_⟩
  intro i j m e
  have p := (w.spot _ _).mpr (((send_tail d w i).trans e).trans (send_tail d w j).symm)
  suffices h (send w d (send d w i)) = h (send w d (send d w j)) by
    rwa [send_rev,send_rev] at this
  clear e
  generalize send d w j = b at p ⊢
  induction p with
  | nil => rfl
  | @step a b walk next ih =>
    have u : ¬arc d f (send w d a) := by
      intro l
      have r := arc.tail d l
      rw [send_tail, ← (w.spot _ _).mp walk, send_tail] at r
      exact m r
    refine ih.trans ((edge _ u).trans (t.follows _ _ ?_))
    rw [send_mate,send_rev,send_rev,←next]
    exact twin_next w _

theorem inner_face (k : Firm G) (f : d.X) :
    ∃ g, arc w g (send d w f) ∧ ∀ x, arc w g (send d w x) → arc d f x := by
  obtain ⟨c,t⟩ := face_gauge d w k f
  have h := Transfer.shade d w t
  let good := fun z => ∀ x, c z = c x → arc d f x
  have one : good f ∨ good (d.s.t f) := by
    apply Classical.or_iff_not_imp_left.mpr
    intro m y e
    apply Classical.byContradiction; intro q
    apply m; intro x l
    apply Classical.byContradiction; intro p
    exact ((t.jump f).mpr (.inl (same.here _ _)))
      ((l.trans (peripheral k d h p q)).trans e.symm)
  have subset (z) (p : good z) (x) (l : arc w (send d w z) (send d w x)) : arc d f x := by
    rcases l with l|l
    · exact p x (t.follows _ _ l)
    rw [←send_mate] at l
    have s := arc.mate d (p _ (t.follows _ _ l))
    rwa [d.s.inv] at s
  rcases one with m|m
  · exact ⟨_, .inl (same.here _ _), subset _ m⟩
  exact ⟨_, .inr (by rw [send_mate]; exact same.here _ _), subset _ m⟩

end Reach.Rigidity
