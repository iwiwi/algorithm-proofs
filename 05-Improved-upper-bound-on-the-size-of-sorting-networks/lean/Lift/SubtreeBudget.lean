module

-- Adapted from SortForge by Anton Totomanov.
-- MIT, copyright 2026 totomanov. See THIRD_PARTY.md for revision and notice.

public import Lift.SubtreeBudgetNet

@[expose] public section
namespace SubtreeBudget

/-- Directed disagreement metric `Δ(u, w)` on `[0, r)`: larger of the two directed disagreement counts. -/
def deltaDisagree (r : Nat) (u w : Nat → Bool) : Nat :=
  max ((List.range r).countP fun i => u i && !w i)
      ((List.range r).countP fun i => !u i && w i)

def hammingDist (r : Nat) (u w : Nat → Bool) : Nat :=
  (List.range r).countP fun i => u i != w i

theorem deltaDisagree_le_hammingDist (r : Nat) (u w : Nat → Bool) :
    deltaDisagree r u w ≤ hammingDist r u w := by
  have hle : ∀ (q : Nat → Bool), (∀ i, q i = true → (u i != w i) = true) →
      (List.range r).countP q ≤ hammingDist r u w := by
    intro q hq; unfold hammingDist
    suffices ∀ l : List Nat, l.countP q ≤ l.countP (fun i => u i != w i) from this (List.range r)
    intro l; induction l with
    | nil => exact Nat.le_refl 0
    | cons a as ih =>
      simp only [List.countP_cons]
      cases hqa : q a
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have := hq a hqa; simp only [this, ↓reduceIte]; omega
  have h1 := hle (fun i => u i && !w i) (fun i h => by cases hu : u i <;> cases hw : w i <;> simp_all)
  have h2 := hle (fun i => !u i && w i) (fun i h => by cases hu : u i <;> cases hw : w i <;> simp_all)
  unfold deltaDisagree
  have hmax : ∀ a b : Nat, max a b = if a ≤ b then b else a := fun _ _ => rfl
  rw [hmax]; split <;> omega

end SubtreeBudget
