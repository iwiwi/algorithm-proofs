module

public import Std

@[expose] public section

namespace Two

/-- One occurrence of a half-open interval with its current handle. -/
structure Job where
  id : Nat
  l : Nat
  r : Nat
  deriving DecidableEq, Repr

/-- Number of occurrences covering a time. -/
def depth (p : List Job) (t : Nat) : Nat :=
  p.countP fun j => decide (j.l ≤ t ∧ t < j.r)

/-- At most two selected occurrences cover any time. -/
def Feasible (p : List Job) : Prop := ∀ t, depth p t ≤ 2

/-- The occurrences partition into two machine lists, each of depth at most one. -/
def Schedulable (p : List Job) : Prop :=
  ∃ a b, p.Perm (a ++ b) ∧ (∀ t, depth a t ≤ 1) ∧ (∀ t, depth b t ≤ 1)

/-- The bound is attained by a sublist and holds for every feasible sublist. -/
def Maximum (p : List Job) (k : Nat) : Prop :=
  (∃ s, s.Sublist p ∧ Feasible s ∧ s.length = k) ∧
  ∀ s, s.Sublist p → Feasible s → s.length ≤ k

end Two
