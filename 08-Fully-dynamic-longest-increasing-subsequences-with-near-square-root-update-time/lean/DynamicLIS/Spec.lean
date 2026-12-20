module

public import Std

@[expose] public section

/-!
The problem specification does not use patience sorting or an LIS algorithm.
All ranks here and in the implementation are zero based.
-/
set_option autoImplicit false

namespace DynamicLIS

variable {α : Type}

/-- An exact length is attained, and bounds *every* strictly increasing
    sublist. A sublist witnesses the order of positions, including repeats. -/
def Exact [LT α] (w : List α) (n : Nat) : Prop :=
  (∃ z : List α, z.Sublist w ∧ z.Pairwise (· < ·) ∧ z.length = n) ∧
  ∀ z : List α, z.Sublist w → z.Pairwise (· < ·) → z.length ≤ n

theorem Exact.unique [LT α] {w : List α} {a b : Nat}
    (ha : Exact w a) (hb : Exact w b) : a = b := by
  obtain ⟨x, hx, hxi, rfl⟩ := ha.1
  obtain ⟨y, hy, hyi, rfl⟩ := hb.1
  exact Nat.le_antisymm (hb.2 _ hx hxi) (ha.2 _ hy hyi)

inductive Edit (α : Type) where
  | insert (rank : Nat) (value : α)
  | delete (rank : Nat)
  | substitute (rank : Nat) (value : α)
  deriving Repr

/-- A fixed maximum length n is supplied to the structure. -/
def Edit.legal (e : Edit α) (n : Nat) (w : List α) : Prop :=
  w.length ≤ n ∧ match e with
  | .insert i _ => i ≤ w.length ∧ w.length < n
  | .delete i | .substitute i _ => i < w.length

def Edit.apply (e : Edit α) (w : List α) : List α :=
  match e with
  | .insert i x => w.take i ++ x :: w.drop i
  | .delete i => w.take i ++ w.drop (i+1)
  | .substitute i x => w.take i ++ x :: w.drop (i+1)

theorem Edit.length_le {w : List α} {n : Nat} {e : Edit α} (h : e.legal n w) :
    (e.apply w).length ≤ n := by
  cases e <;> simp [legal, apply] at * <;> omega

/-- We state the goal on all n ≤ b² for every b ≥ 1. Taking the smallest
    such b gives the ceiling square root (use b=1 for n=0). -/
def logFactor (b : Nat) := Nat.log2 (b+1) + 1

end DynamicLIS
