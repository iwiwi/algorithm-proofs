module

public import Diameter.Meter

@[expose] public section

/-!
# Constant records over intervals of versions

Intervals are half open. A boundary strictly inside an interval
can remain strictly inside at most one of the two children. Thus
the unsettled records, including both copies sent to the children,
are covered by a sum over internal boundaries.
-/

namespace Diameter.TimeLine

structure Span (A : Type) where
  start : Nat
  stop : Nat
  data : A
  deriving Repr

variable {A B : Type} {l m r i : Nat} {xs ys : List (Span A)}

def now (i : Nat) (xs : List (Span A)) : List A :=
  (xs.filter (fun x => decide (x.start ≤ i ∧ i < x.stop))).map Span.data

def inside (l r t : Nat) : Nat := if l < t ∧ t < r then 1 else 0

def changes (l r : Nat) : List (Span A) → Nat
  | [] => 0
  | x::xs => inside l r x.start + inside l r x.stop + changes l r xs

def fixed (l r : Nat) (x : Span A) := x.start ≤ l ∧ r ≤ x.stop
def shifting (l r : Nat) (x : Span A) := x.start < r ∧ l < x.stop ∧ ¬fixed l r x

instance (l r : Nat) (x : Span A) : Decidable (fixed l r x) := by
  unfold fixed; infer_instance
instance (l r : Nat) (x : Span A) : Decidable (shifting l r x) := by
  unfold shifting; infer_instance

def stable (l r : Nat) (xs : List (Span A)) :=
  (xs.filter (fun x => decide (fixed l r x))).map Span.data

def moving (l r : Nat) (xs : List (Span A)) :=
  xs.filter (fun x => decide (shifting l r x))

theorem now_cons (x : Span A) :
    now i (x::xs) = if x.start ≤ i ∧ i < x.stop then x.data :: now i xs else now i xs := by
  simp only [now,List.filter_cons,decide_eq_true_eq]
  split <;> rfl

theorem stable_cons (x : Span A) :
    stable l r (x::xs) = if fixed l r x then x.data :: stable l r xs else stable l r xs := by
  simp only [stable,List.filter_cons,decide_eq_true_eq]
  split <;> rfl

theorem moving_cons (x : Span A) :
    moving l r (x::xs) = if shifting l r x then x :: moving l r xs else moving l r xs := by
  simp only [moving,List.filter_cons,decide_eq_true_eq]

theorem decomposition (lo : l ≤ i) (hi : i < r) (xs : List (Span A)) :
    (now i xs).Perm (stable l r xs ++ now i (moving l r xs)) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [now_cons,stable_cons,moving_cons]
    by_cases same : fixed l r x
    · have live : x.start ≤ i ∧ i < x.stop := by unfold fixed at same; omega
      have settled : ¬shifting l r x := fun h => h.2.2 same
      rw [ite_eq_left live,ite_eq_left same,ite_eq_right settled,List.cons_append]
      exact .cons _ ih
    rw [ite_eq_right same]
    split
    next live =>
      have active : shifting l r x := ⟨by omega,by omega,same⟩
      rw [ite_eq_left active,now_cons,ite_eq_left live]
      exact (List.Perm.cons _ ih).trans List.perm_middle.symm
    next dead =>
      split
      · rw [now_cons,ite_eq_right dead]; exact ih
      exact ih

theorem stable_length (l r : Nat) (xs : List (Span A)) :
    (stable l r xs).length ≤ xs.length := by simp [stable,List.length_filter_le]

theorem now_length (i : Nat) (xs : List (Span A)) :
    (now i xs).length ≤ xs.length := by simp [now,List.length_filter_le]

theorem moving_length (l r : Nat) (xs : List (Span A)) :
    (moving l r xs).length ≤ changes l r xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [moving_cons,changes]
    split
    · rename_i h
      unfold shifting fixed at h
      rw [List.length_cons]
      unfold inside
      split <;> split <;> omega
    omega

theorem changes_bound (l r : Nat) (xs : List (Span A)) :
    changes l r xs ≤ 2*xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [changes,List.length_cons]
    unfold inside
    split <;> split <;> omega

theorem changes_split (left : l ≤ m) (right : m ≤ r) (xs : List (Span A)) :
    changes l m (moving l r xs) + changes m r (moving l r xs) ≤ changes l r xs := by
  have sub (x : Nat) : inside l m x + inside m r x ≤ inside l r x := by
    unfold inside; split <;> split <;> split <;> omega
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [moving_cons,changes]
    split
    · rw [changes,changes]
      have := sub x.start
      have := sub x.stop
      omega
    omega

theorem unit (xs : List (Span A)) : moving l (l+1) xs = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x _
  rw [decide_eq_true_eq]
  unfold shifting fixed
  omega

/-- A plain binary sequence of answers, indexed by the version. -/
inductive Book (A : Type) where
  | leaf (x : A)
  | branch (m : Nat) (left right : Book A)

def Book.get (i : Nat) : Book A → Meter A
  | .leaf x => ⟨x,1⟩
  | .branch m a b => if i < m then (a.get i).add 1 else (b.get i).add 1

end Diameter.TimeLine
