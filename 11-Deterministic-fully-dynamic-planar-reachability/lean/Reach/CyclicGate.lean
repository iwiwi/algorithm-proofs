module
public import Reach.CyclicBand

@[expose] public section

/-! For a tree edge the descendants occupy exactly the interval between its two directed occurrences when the tour starts outside the subtree. -/
namespace Reach.Chords
open Wagner Flux Tape
variable {X Y : Type} {a b c d x y z : X} {f g : X → X}
  {s t u : Rig X}

variable {k : X → Nat} {P : PredV X}

structure Gate (f : X → X) (a b : X) (P : PredV X) : Prop where
  out : ¬P a
  inside : P b
  enter : P (f a)
  leave : ¬P (f b)
  away : ∀ x, x ≠ a → x ≠ b → (P (f x) ↔ P x)

theorem Gate.ne (v : Gate f a b P) : a≠b := fun t => v.out (t.symm ▸ v.inside)

theorem Gate.constant (v : Gate f a b P) (p : Orbit (twist f a b) x y) : P x ↔ P y := by
  apply Iff.of_eq
  apply orbit_const _ p
  intro z
  apply propext
  by_cases h : z=a
  · rw [h,twist,trade_left]; exact iff_of_false v.leave v.out
  by_cases w : z=b
  · rw [w,twist,trade_right]; exact iff_of_true v.enter v.inside
  rw [twist,trade_else h w]
  exact v.away _ h w

variable [Listed X]

theorem Gate.order (v : Gate f a b P) (p : Inject f) (q : Linear f k)
    (start : k c = 0) (outside : ¬P c) :
    k a < k b ∧ ∀ x, P x ↔ k a < k x ∧ k x ≤ k b := by
  have u : ¬(band k a b c ↔ band k a b b) := by
    intro h
    exact outside ((v.constant ((cut_iff p q v.ne).mpr h)).mpr v.inside)
  have t : k a < k b := by unfold band at u; omega
  refine ⟨t,?_⟩
  intro x
  constructor
  · intro h
    have r : ¬(band k a b x ↔ band k a b a) := by
      intro z
      exact v.out ((v.constant ((cut_iff p q v.ne).mpr z)).mp h)
    unfold band at r; omega
  intro h
  exact (v.constant ((cut_iff p q v.ne).mpr
    (show band k a b x ↔ band k a b b by unfold band; omega))).mpr v.inside

omit [Listed X] in
theorem Divide.gate (h : Divide s a P) : Gate s.face a (s.t a) (fun x => ¬P x) where
  out := fun t => t h.out
  inside := h.inside
  enter := fun t => h.inside ((h.corner _).mp t)
  leave := fun t => t ((h.corner _).mpr (by rw [s.inv]; exact h.out))
  away x p q := not_congr ((h.corner _).trans (h.away _ p q))

end Reach.Chords
