module
public import Reach.KeepEnvelope

@[expose] public section

/-! An intrinsic description of a node by its unordered partition of the real edges. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

variable {L : PredV (PredV E)}

structure Node (p : E → PredV V) (J : PredV E) (k : Nat) (L : PredV (PredV E)) : Prop
    extends StrongParts p J k L where
  third : ∀ A B, L A → L B → B ≠ J ⊟ A
  triple : ∀ A, L A → ¬solo (J ⊟ A)
  sits : ∀ B, strongSide p J k B →
    (∃ A, L A ∧ B ⊑ A) ∨ ∃ A, L A ∧ J ⊟ B ⊑ A

theorem fitted (a : strongSide p J k A) (b : Tight p J k B) :
    B ⊑ A ∨ J ⊟ B ⊑ A ∨ B ⊑ J ⊟ A ∨ J ⊟ B ⊑ J ⊟ A := by
  apply Classical.byContradiction; intro h
  have f : ¬B ⊑ A := fun u => h (.inl u)
  have i : ¬J ⊟ B ⊑ A := fun u => h (.inr (.inl u))
  have j : ¬B ⊑ J ⊟ A := fun u => h (.inr (.inr (.inl u)))
  have l : ¬J ⊟ B ⊑ J ⊟ A := fun u => h (.inr (.inr (.inr u)))
  apply a.2 _ b
  constructor
  · apply Classical.byContradiction; intro n
    exact j (fun e t => ⟨b.le _ t,fun v => n ⟨e,v,t⟩⟩)
  · apply Classical.byContradiction; intro n
    exact l (fun e t => ⟨t.1,fun v => n ⟨e,v,t.2⟩⟩)
  · apply Classical.byContradiction; intro n
    exact f (fun e t => Classical.byContradiction (fun w => n ⟨e,t,w⟩))
  apply Classical.byContradiction; intro n
  exact i (fun e t => Classical.byContradiction (fun w => n ⟨e,t.1,fun v => v.elim w t.2⟩))

theorem proper_opposite (a : A ⊑ J) (h : B ⊏ A) : J ⊟ A ⊏ J ⊟ B :=
  proper_of (between h.le) (h.more.imp (fun _ t => ⟨⟨a _ t.1,t.2⟩,fun v => v.2 t.1⟩))

theorem nonsolo_above (u : A ⊏ B) (l : filled A) : ¬solo B :=
  fun s => u.ne (u.le.anti (s.le u.le l))

variable [Listed E] [Listed V] (a : strongSide p J k A) (t : bounded p J k) (w : ¬solo A)
include a t w

theorem fits_in (v : strongSide p J k B) (u : B ⊑ A) :
    (∃ D, hub p J k A D ∧ B ⊑ D) ∨ ∃ D, hub p J k A D ∧ J ⊟ B ⊑ D := by
  by_cases h : B = A
  · rw [h]; exact .inr ⟨_,.inl rfl,sub.refl _⟩
  obtain ⟨e,m⟩ := v.1.inside
  obtain ⟨C,g,h'⟩ := child_at a t w (u _ m)
  exact .inl ⟨_,.inr g,g.subordinate v ⟨u,h⟩ a.1.outside h' m⟩

theorem hub_node : Node p J k (hub p J k A) := by
  refine ⟨hub_parts a t w,?_,?_,?_⟩
  · rintro B C (h|h) (l|l)
    · rw [show B = J ⊟ A from h,back a.1.le,show C = J ⊟ A from l]
      obtain ⟨e,m⟩ := a.1.inside
      exact fun g => (show (J ⊟ A) e from g.symm ▸ m).2 m
    · rw [show B = J ⊟ A from h,back a.1.le]; exact l.below.ne
    · rw [show C = J ⊟ A from l]; exact (proper_opposite a.1.le h.below).ne
    obtain ⟨e,m,o⟩ := a.1.outside
    have g : (J ⊟ B) e := ⟨m,fun u => o (h.inside _ u)⟩
    exact fun eq => o (l.inside _ (eq.symm ▸ g))
  · rintro B (h|h)
    · rw [show B=J ⊟ A from h,back a.1.le]; exact w
    exact nonsolo_above (proper_opposite a.1.le h.below) a.1.outside
  intro B b
  rcases fitted a b.1 with i|i|i|i
  · exact fits_in a t w b i
  · have h := fits_in a t w b.rev i
    rw [back b.1.le] at h
    exact h.symm
  · exact .inl ⟨_,.inl rfl,i⟩
  exact .inr ⟨_,.inl rfl,i⟩

end Reach.Sep
