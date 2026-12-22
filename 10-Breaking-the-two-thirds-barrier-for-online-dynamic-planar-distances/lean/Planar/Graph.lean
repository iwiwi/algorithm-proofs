module
public import Planar.Model

@[expose] public section

/-! Nonnegative integral lengths. A finite answer contains a walk witness
    and a lower bound over all walks, including ones with repeated edges. -/
namespace Planar

variable {V E : Type} {G : Graph V E} {w w' : E → Nat}

theorem exact_unique {s t : V} {a b : Option Nat} (ha : Exact G w s t a)
    (hb : Exact G w s t b) : a = b := by
  cases a <;> cases b <;> simp only [Exact] at *
  · exact False.elim (ha _ hb.1)
  · exact False.elim (hb _ ha.1)
  · exact congrArg some (Nat.le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1))

theorem Walk.append {s x t : V} {a b : Nat} (p : Walk G w s x a)
    (q : Walk G w x t b) : Walk G w s t (a+b) := by
  induction p with
  | nil => simpa using q
  | cons e _ ih => rw [Nat.add_assoc]; exact .cons e (ih q)

theorem Walk.mono {s t : V} {a : Nat} (h : ∀ e, w e ≤ w' e)
    (p : Walk G w' s t a) : ∃ b ≤ a, Walk G w s t b := by
  induction p with
  | nil s => exact ⟨_, Nat.le_refl _, .nil s⟩
  | cons e _ ih =>
    obtain ⟨b,hb,pb⟩ := ih
    exact ⟨_, Nat.add_le_add (h e) hb, .cons e pb⟩

theorem Walk.reprice {s t : V} {a : Nat} (p : Walk G w s t a) (u : E → Nat) :
    ∃ b, Walk G u s t b := by
  induction p with
  | nil s => exact ⟨_, .nil s⟩
  | cons e _ ih =>
    obtain ⟨_,pb⟩ := ih
    exact ⟨_, .cons e pb⟩

theorem unreachable_iff {s t : V} :
    Exact G w s t none ↔ Exact G w' s t none :=
  ⟨fun h _ p => by obtain ⟨_,p'⟩ := p.reprice w; exact h _ p',
   fun h _ p => by obtain ⟨_,p'⟩ := p.reprice w'; exact h _ p'⟩

end Planar
