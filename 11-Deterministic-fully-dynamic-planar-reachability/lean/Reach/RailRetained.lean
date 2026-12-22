module
public import Reach.RailOverlay

@[expose] public section

/-! Stale records in the persistent dictionary obey the same word bound as newly computed records. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}

open Word
def Retains (S T h) (B : List Nat) (t : Overlay) :=
  ∀ d, 1 < d → (∀ k ≤ h, ∀ i, present S T k i →
    ∀ (f : Flux.Signal Nat) (C : List Nat), C ⊆ B → valid d (put (full S T f C k i))) →
    valid d (put t)

variable {B C P : List Nat} {t : Overlay} {d : Nat}

theorem Retains.blank (S T h B) : Retains S T h B .tip :=
  fun _ l _ => Tree.valid_tip l

theorem Retains.more (z : Retains S T h B t) (m : B ⊆ C) : Retains S T h C t :=
  fun _ l g => z _ l (fun k u i x f _ r => g k u i x f _ (List.Subset.trans r m))

theorem retain_writes {l : List Write} (y : 1 < d) (z : valid d (put t))
    (g : ∀ x ∈ l, valid d (put x.2)) : valid d (put (l.foldl Tree.save t)) := by
  induction l generalizing t with
  | nil => exact z
  | cons x l ih =>
    exact ih (Tree.valid_set (v:=some x.2) y z ⟨y,g x (.head _)⟩ x.1)
      (fun _ m => g _ (.tail _ m))

theorem Retains.extend (z : Retains S T h B t) (q : Ready S T R) (m : Legal S T P)
    (u : d ≤ h+1) (a b f) :
    Retains S T h B (fixUp S T f B P a b d t) := by
  intro D y g
  apply retain_writes y (z _ y g)
  intro w e
  obtain ⟨k,s,i,l,rfl⟩ := changed.mp e
  exact g k (by omega) i (q.impact_live m (selected.mp l).1) f B (List.Subset.refl _)

structure Stored (S : Foil.Sheet) (T : Foil.Tags) (h : Nat) (B : List Nat) where
  k : Nat
  limit : k ≤ h
  i : Nat
  valid : present S T k i
  f : Flux.Signal Nat
  C : List Nat
  smaller : C ⊆ B

end
end Reach.Rails
