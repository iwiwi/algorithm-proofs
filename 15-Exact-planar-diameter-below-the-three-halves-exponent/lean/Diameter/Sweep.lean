module

public import Std

@[expose] public section

/-!
# Feasibility in a sequence of ordered tests

Rows are numbered from zero. A state k represents either failure (k = 0)
or the row k-1. Rightmost selection needs just a search over one prefix,
even if feasible rows do not form an interval.
-/

namespace Diameter

/-- For each pair of rows, a strict win by the later row precludes a
strict loss to the earlier row at a later test. -/
def Cross (a b : Nat → Bool) : Prop :=
  ∀ i j, i < j → a i = false → a j = true → b i = true → b j = true

/-- Length of the shortest prefix containing all passing rows below k. -/
def lastPass (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => if p k then k+1 else lastPass p k

theorem lastPass_le (p : Nat → Bool) (k : Nat) : lastPass p k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [lastPass]; split <;> omega

theorem lastPass_pass {p : Nat → Bool} {k j : Nat} (h : lastPass p k = j+1) :
    p j = true := by
  induction k with
  | zero => simp [lastPass] at h
  | succ k ih =>
    rw [lastPass] at h
    split at h
    · have : k = j := by omega
      subst j
      assumption
    · exact ih h

theorem lastPass_greatest {p : Nat → Bool} {k i : Nat} (h : i < k) (hi : p i = true) :
    i < lastPass p k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [lastPass]
    split
    · exact h
    · have : i ≠ k := by intro e; subst i; contradiction
      exact ih (by omega)

/-- All passing indices belong to the input prefix. The final index in
a nonempty output prefix passes every test. -/
def Best (n : Nat) (ps : List (Nat → Bool)) (k : Nat) : Prop :=
  k ≤ n ∧
  (∀ j, k = j+1 → ∀ p ∈ ps, p j = true) ∧
  (∀ i, i < n → (∀ p ∈ ps, p i = true) → i < k)

theorem Best.step {n k : Nat} {ps : List (Nat → Bool)} {q : Nat → Bool}
    (h : Best n ps k) (hc : ∀ p ∈ ps, Cross p q) :
    Best n (ps ++ [q]) (lastPass q k) := by
  have le := lastPass_le q k
  refine ⟨Nat.le_trans le h.1, ?_, ?_⟩
  · intro i hi p hp
    have qi := lastPass_pass hi
    rcases List.mem_append.mp hp with prev | now
    · cases k with
      | zero => omega
      | succ j =>
        have pj := h.2.1 j rfl p prev
        by_cases eq : i = j
        · exact eq.symm ▸ pj
        cases pi : p i with
        | true => rfl
        | false =>
          have qj := hc p prev i j (by omega) pi pj qi
          have := lastPass_greatest (k := j+1) (Nat.lt_succ_self _) qj
          omega
    · have : p = q := by simpa using now
      exact this.symm ▸ qi
  · intro i ih ip
    exact lastPass_greatest
      (h.2.2 i ih fun p hp => ip p (List.mem_append_left _ hp))
      (ip q (by simp))

/-- A left-to-right scan with one prefix length of state. The implementation
of a single step here is a linear reference scan. -/
def sweep (n : Nat) (ps : List (Nat → Bool)) : Nat :=
  ps.foldl (fun k p => lastPass p k) n

theorem sweep_general {n k : Nat} (ps qs : List (Nat → Bool)) (h : Best n ps k)
    (hc : (ps ++ qs).Pairwise Cross) :
    Best n (ps ++ qs) (sweep k qs) := by
  induction qs generalizing ps k with
  | nil => simpa [sweep] using h
  | cons q qs ih =>
    have before : ∀ p ∈ ps, Cross p q :=
      fun p hp => (List.pairwise_append.mp hc).2.2 p hp q (by simp)
    have hh := ih (ps ++ [q]) (h.step before) (by simpa using hc)
    simpa [sweep] using hh

theorem sweep_correct (n : Nat) (ps : List (Nat → Bool)) (hc : ps.Pairwise Cross) :
    Best n ps (sweep n ps) := by
  simpa using sweep_general [] ps (n := n) (k := n) (by simp [Best]) (by simpa)

/-- The crossing implication survives replacing intervals of tests by
a single conjunction for each interval. -/
theorem cross_blocks {ps qs : List (Nat → Bool)}
    (h : ∀ p ∈ ps, ∀ q ∈ qs, Cross p q) :
    Cross (fun i => ps.all (· i)) (fun i => qs.all (· i)) := by
  intro i j lt hi hj qi
  simp only [List.all_eq_true] at hj qi ⊢
  have fails : ¬ (∀ p ∈ ps, p i = true) := by
    intro yes
    have bad : ps.all (· i) = true := List.all_eq_true.mpr yes
    exact Bool.noConfusion (hi.symm.trans bad)
  intro q hq
  cases hqj : q j with
  | true => rfl
  | false =>
    apply False.elim
    apply fails
    intro p hp
    cases hpi : p i with
    | true => rfl
    | false =>
      have := h p hp q hq i j lt hpi (hj p hp) (qi q hq)
      exact hqj.symm.trans this

end Diameter
