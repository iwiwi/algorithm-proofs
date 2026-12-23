module

public import Std

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

/-! Spherical map, initialization tape and answer format. -/
namespace Planar.Target

inductive Along {α : Type} (next : α → α) (x : α) : α → Prop
  | refl : Along next x x
  | more {y} : Along next x y → Along next x (next y)

abbrev Dart (h : Nat) := Fin h × Bool

def flip {h} (d : Dart h) : Dart h := (d.1, !d.2)

def code {h} (d : Dart h) : Nat := 2 * d.1.val + d.2.toNat

/-- The last k undirected edges are for connectivity of the map only.
    Each genuine arc is a separate ribbon, oriented from false to true. -/
structure Map (n m k : Nat) where
  atV : Dart (m+k) → Fin n
  rot : Dart (m+k) → Dart (m+k)

def spherical {n m k} (g : Map n m k) : Prop :=
  (∀ d, ∃ e, g.rot e = d) ∧
  (∀ x y, g.atV x = g.atV y ↔ Along g.rot x y) ∧
  (∀ v, ∃ d, g.atV d = v) ∧
  (∀ p : Fin n → Prop, (∀ d, p (g.atV d) → p (g.atV (flip d))) →
    ∀ x y, p x → p y) ∧
  ∃ F : Nat, n + F = m+k+2 ∧ ∃ face : Dart (m+k) → Fin F,
    (∀ i, ∃ d, face d = i) ∧
    (∀ x y, face x = face y ↔ Along (fun d => g.rot (flip d)) x y)

end Planar.Target

namespace Planar

theorem least_witness (P : Nat → Prop) {c : Nat} (hc : P c) :
    ∃ d, P d ∧ ∀ a, P a → d ≤ a := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    by_cases k : ∃ a, a < c ∧ P a
    · obtain ⟨a,ha,hp⟩ := k
      exact ih a ha hp
    · refine ⟨c, hc, fun a h => ?_⟩
      exact Nat.le_of_not_gt fun lt => k ⟨a,lt,h⟩

end Planar
