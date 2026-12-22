module

public import RangeMode.FiberPrune

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

theorem least {p : Nat → Prop} (h : ∃ a, p a) : ∃ a, p a ∧ ∀ j, p j → a ≤ j := by
  obtain ⟨a,ha⟩ := h
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases hs : ∃ b < a, p b
    · obtain ⟨b,hb,hp⟩ := hs; exact ih b hb hp
    exact ⟨a,ha,fun j hj => Nat.le_of_not_lt fun hh => hs ⟨j,hh,hj⟩⟩

namespace Graph
namespace Core
variable {g : Graph} {d : Nat}

def reach (z : g.Core d) : Nat → Nat → Prop
  | 0, x => x=z.root
  | r+1, x => z.reach r x ∨ ∃ e ∈ g.atV x z.E, z.reach r (g.nbr x e)

theorem farther {z : g.Core d} {i j x : Nat} (h : i ≤ j) (hv : z.reach i x) : z.reach j x := by
  induction h with
  | refl => exact hv
  | step h ih => rw [reach]; exact Or.inl ih

theorem inside {z : g.Core d} {x r : Nat} (hv : z.reach r x) : x ∈ z.V := by
  induction r with
  | zero => rw [reach] at hv; rw [hv]; exact z.src
  | succ r ih =>
    rw [reach] at hv
    rcases hv with h|⟨e,he,_⟩
    · exact ih h
    obtain ⟨h,hx⟩ := touch.mp he
    rcases hx with h₁|h₂
    · rw [← h₁]; exact (z.ok e h).2.1
    · rw [← h₂]; exact (z.ok e h).2.2

theorem extend {z : g.Core d} {x r e : Nat} (hv : z.reach r x) (he : e ∈ g.atV x z.E) :
    z.reach (r+1) (g.nbr x e) := by
  obtain ⟨h,hx⟩ := touch.mp he
  obtain ⟨h₁,h₂⟩ := symmetric hx
  rw [reach]
  exact Or.inr ⟨e,touch.mpr ⟨h,h₁⟩,h₂.symm ▸ hv⟩

def Near (z : g.Core d) (x e : Nat) :=
  ∀ i, z.reach (i+1) x → x ≠ z.root → e ∈ g.atV x z.E ∧ z.reach i (g.nbr x e)

theorem parent_exists (z : g.Core d) (x : Nat) : ∃ e, z.Near x e := by
  by_cases hx : x = z.root
  · exact ⟨0,fun _ _ he => False.elim (he hx)⟩
  by_cases hr : ∃ i, z.reach (i+1) x
  · obtain ⟨a,ha,hm⟩ := least hr
    rw [reach] at ha
    rcases ha with h|⟨e,he,hv⟩
    · cases a with
      | zero => exact False.elim (hx h)
      | succ a => have := hm a h; omega
    · exact ⟨e,fun j hj _ => ⟨he,farther (hm j hj) hv⟩⟩
  exact ⟨0,fun j hj _ => False.elim (hr ⟨j,hj⟩)⟩

noncomputable def parent (z : g.Core d) (x : Nat) := Classical.choose (z.parent_exists x)
theorem near (z : g.Core d) (x : Nat) : z.Near x (z.parent x) :=
  Classical.choose_spec (z.parent_exists x)

end Core
end Graph

end RangeMode.Fiber
