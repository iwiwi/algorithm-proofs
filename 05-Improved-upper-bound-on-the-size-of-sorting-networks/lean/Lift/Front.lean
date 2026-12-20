module

public import Lift.Likelihood

/-! # Observations restricted to the first levels -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {d j m : Nat}

inductive Top (d m : Nat) : Nat → Type where
  | base : Top d m 0
  | fork {j : Nat} (π : Fin (width (d+j+1) m) → Fin (width (d+j+1) m))
      (u v : Top d m j) : Top d m (j+1)

/-- Expectation on just the j layers before the frontier. -/
def frontExp : {j : Nat} → (Top d m j → Rat) → Rat
  | 0, f => f .base
  | j+1, f =>
      sumListRat (fun π =>
        frontExp (fun S => frontExp (fun T => f (.fork π S T)))) (perms (width (d+j+1) m)) /
      fact (width (d+j+1) m)

def outcome : {j : Nat} → Top d m j → Word (width (d+j) m) → Panel (Word (width d m)) j
  | 0, .base, x => .leaf x
  | _+1, .fork π S T, x =>
      .fork (outcome S (leftHalf (x ∘ π))) (outcome T (rightHalf (x ∘ π)))

def counts (T : Top d m j) (x : Word (width (d+j) m)) := loads (outcome T x)

theorem counts_base (x : Word (width (d+0) m)) :
    counts (d:=d) (m:=m) .base x = .leaf (weight x) := rfl

theorem counts_fork (π : Fin (width (d+j+1) m) → Fin (width (d+j+1) m))
    (S T : Top d m j) (x : Word (width (d+(j+1)) m)) :
    counts (.fork π S T) x =
    .fork (counts S (leftHalf (x ∘ π))) (counts T (rightHalf (x ∘ π))) := rfl

/-- Keep the first j levels. Leaf blocks now have width width d m. -/
def trunk (d : Nat) : (j : Nat) → {m : Nat} → Tree (d+j) m → Top d m j
  | 0, _, _ => .base
  | j+1, _, .node π S T => .fork π (trunk d j S) (trunk d j T)

/-- Collapse each subtree beyond the first j levels to its count. -/
def prefixData (d : Nat) : (j : Nat) → DataAt (d+j) → DataAt j
  | 0, p => .leaf (load p)
  | j+1, .fork u v => .fork (prefixData d j u) (prefixData d j v)

/-- Multiply the probabilities of the profiles strictly below the frontier. -/
def suffixProb (d m : Nat) : (j : Nat) → DataAt (d+j) → Rat
  | 0, p => chance m p
  | j+1, .fork u v => suffixProb d m j u * suffixProb d m j v

theorem same_image (T : Tree (d+j) m) (x y : Word (width (d+j) m))
    (h : outcome (trunk d j T) x = outcome (trunk d j T) y) : render T x = render T y := by
  induction j with
  | zero =>
    simp only [trunk,outcome,Panel.leaf.injEq] at h
    exact congrArg _ h
  | succ j ih =>
    cases T with
    | node π S T =>
      simp only [trunk,outcome,render,Panel.fork.injEq] at h ⊢
      exact ⟨ih S _ _ h.1,ih T _ _ h.2⟩

theorem pref_read (T : Tree (d+j) m) (h : ValidTree T) (x : Word (width (d+j) m)) :
    prefixData d j (read T x) = counts (trunk d j T) x := by
  induction j with
  | zero => rw [prefixData,load_read T h]; rfl
  | succ j ih =>
    cases T with
    | node π S T =>
      rw [read_fork,prefixData,trunk,counts_fork,ih S h.2.1,ih T h.2.2]

end Profiles
end VariableTree
