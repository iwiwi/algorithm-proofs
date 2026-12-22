module

public import Interval.Terminals

@[expose] public section

namespace Interval.Retention

/-- A balanced event partition pruned at counts below two. The load at
each node can include arbitrary tombstones and historical charges.
The final two indices sum the scaled square-root and minimum of the
load and the *actual* number of distinct terminal times at high nodes. -/
inductive Partition : (leaves anchors bound : Nat) → Pool → (copy records : Nat) → Prop
  | stop {m a b : Nat} {p : Pool} :
      ¬high p → p.length ≤ m → Partition m a b p 0 0
  | branch {m n a d b c x y k j : Nat} {l r : Pool} :
      Partition m a b l x k → Partition n d c r y j →
      Sorted (l++r) → Starts b (l++r) → Ends c l → b ≤ c →
      high (l++r) → 4*m ≤ 3*(m+n) → 4*n ≤ 3*(m+n) →
      Partition (m+n) (a+d) b (l++r)
        (x+y+mass ((a+d)*(terminals (l++r) b).length))
        (k+j+min (a+d) (terminals (l++r) b).length)

variable {m a b x k : Nat} {p : Pool}

def exitWeight (m b : Nat) (p : Pool) :=
  if high p then (terminals p b).length else 4*m

theorem Partition.size (t : Partition m a b p x k) : p.length ≤ m := by
  induction t with
  | stop _ h => exact h
  | branch _ _ _ _ _ _ _ _ _ lh rh =>
    rw [List.length_append]
    exact Nat.add_le_add lh rh

theorem Partition.region (t : Partition m a b p x k) :
    Region m a (exitWeight m b p) x k := by
  induction t with
  | stop low _ =>
    rw [exitWeight, ite_eq_right low]
    exact .low ..
  | @branch m n a d b c x y k j l r lt rt ord lo ends bc h bl br lh rh =>
    rw [exitWeight, ite_eq_left h]
    have size : (terminals (l++r) b).length ≤ m+n :=
      Nat.le_trans (terminal_bound ord lo h) (by
        rw [List.length_append]
        exact Nat.add_le_add lt.size rt.size)
    apply Region.high lh rh size _ _ bl br
    · rw [exitWeight]
      split
      · exact terminals_left l r b
      · omega
    · rw [exitWeight]
      split
      · exact terminals_right ends bc
      · omega

theorem Partition.bound (t : Partition m a b p x k) :
    256*k ≤ x ∧ x ≤ 64*mass (a*(4*m)) := by
  have := t.region.packed
  omega

/-- Binary batches in descending order of width. Independent event
partitions suffice, so an old map, its replacement, and a prefix
immediately below it can be bounded by separate applications. -/
inductive Batches (n : Nat) : (limit copy records : Nat) → Prop
  | empty (limit : Nat) : Batches n limit 0 0
  | add {m a s t b limit x k y l : Nat} {p : Pool} :
      Partition m a b p x k → m ≤ 2*n → a ≤ 2*s → s ≤ limit → 2*t ≤ s →
      Batches n t y l → Batches n limit (x+y) (k+l)

theorem Batches.extract {n limit : Nat} (t : Batches n limit x k) : Pile n limit x k := by
  induction t with
  | empty => exact .empty _
  | add root size load cap drop _ ih => exact .push root.region size load cap drop ih

/-- Linear aggregate over all live batches, for real greedy output sets.
This controls normalized mark counts and also the weight needed for the
bulk-copying argument. It is a statement about partitions, not a bound
on arbitrary implementations of persistent maps. -/
theorem terminals_linear {n y l : Nat}
    (base : Partition m a b p x k) (size : m ≤ 2*n) (load : a ≤ 2*n)
    (frames : Batches n n y l) :
    256*(k+l) ≤ x+y ∧ x+y ≤ 327680*n ∧ k+l ≤ 1280*n :=
  total_linear base.region size load frames.extract

end Interval.Retention
