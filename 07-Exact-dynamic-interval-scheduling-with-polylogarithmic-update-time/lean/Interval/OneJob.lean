module

public import Interval.Terminals
public import Interval.Compose

@[expose] public section

/-!
Logical correctness of the one-job shortcut in the linear-space
construction. find? specifies the result of a range search. Evaluating
the specification on lists would of course be a linear-time search.
-/
namespace Interval.Retention

def firstJob (p : Pool) (x : Nat) : Out :=
  match p.find? (fun i => decide (x ≤ i.l)) with
  | none => ⟨0,x⟩
  | some j => ⟨1,j.r⟩

def packed (y : Out) : Option Out := if y.count < 2 then none else some y

variable {p l r : Pool} {x a b B C : Nat} {f : Fresh} {A D : List Nat}

theorem scan_zero (c : (scan p x).count = 0) : scan p x = ⟨0,x⟩ := by
  induction p with
  | nil => rfl
  | cons j js ih =>
    rw [scan] at c ⊢
    split at c
    · simp [Out.add] at c
    next h => rw [ite_eq_right h]; exact ih c

theorem all_late (h : ∀ j ∈ p, j.l < x) : scan p x = ⟨0,x⟩ := by
  induction p with
  | nil => rfl
  | cons i is ih =>
    rw [scan, ite_eq_right (Nat.not_le.mpr (h i (by simp)))]
    exact ih (fun j m => h j (List.mem_cons_of_mem i m))

theorem first_exact (small : (scan p x).count < 2) : firstJob p x = scan p x := by
  induction p with
  | nil => rfl
  | cons j js ih =>
    rw [scan] at small ⊢
    split at small
    next hit =>
      simp only [Out.add] at small
      rw [ite_eq_left hit, scan_zero (show (scan js j.r).count = 0 by omega)]
      simp [firstJob, hit, Out.add]
    next miss =>
      rw [ite_eq_right miss]
      simpa [firstJob, miss] using ih small

theorem read_packed (p : Pool) (x : Nat) :
    (packed (scan p x)).getD (firstJob p x) = scan p x := by
  rw [packed]
  split
  next small => exact first_exact small
  · rfl

theorem one_last (c : (scan p x).count = 1) :
    ∃ i, chosen p x = [i] ∧ (scan p x).last = i.r := by
  induction p with
  | nil => simp [scan] at c
  | cons j js ih =>
    rw [scan] at c
    rw [scan, chosen]
    split at c
    next hit =>
      simp only [Out.add] at c
      have z : (scan js j.r).count = 0 := by omega
      have emp := List.length_eq_zero_iff.mp ((chosen_length js j.r).trans z)
      rw [ite_eq_left hit, ite_eq_left hit, emp, scan_zero z]
      exact ⟨j,rfl,rfl⟩
    next miss =>
      rw [ite_eq_right miss, ite_eq_right miss]
      exact ih c

theorem final_one (ord : Sorted p) (c : (scan p a).count = 1)
    (lo : (scan p a).last ≤ x) : scan p x = ⟨0,x⟩ := by
  obtain ⟨i, one, fin⟩ := one_last c
  have h := chosen_feasible p a
  rw [one] at h
  apply all_late
  intro j m
  apply Nat.lt_of_not_ge
  intro start
  have both : Feasible p a [i,j] := by
    refine ⟨?_, h.2.1, by omega, trivial⟩
    intro k mk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mk
    rcases mk with rfl | rfl
    · exact h.1 _ (by simp)
    · exact m
  have ub := scan_upper ord a both
  rw [c] at ub
  contradiction

def Witness (p : Pool) (f : Fresh) (A : List Nat) (a b : Nat) : Option Nat → Prop
  | none => ∀ x, a ≤ x → x ≤ b → Clean p f x
  | some k => 0 < (scan p a).count ∧ k ∈ imageOf p A ∧
    (scan p a).last ≤ k ∧ k ≤ (scan p b).last

def finishTest (p : Pool) (f : Fresh) (lo hi : Nat) :=
  (p.find? fun i => f i && decide (lo ≤ i.r) && decide (i.r ≤ hi)).map Job.r

theorem zero_test (reg : Regular (scan p) B) (ab : a ≤ b) (bb : b ≤ B)
    (eq : (scan p a).count = (scan p b).count) (c : (scan p a).count = 0) :
    Witness p f A a b none := by
  intro x ax xb i m
  have zero := (reg.between ab bb eq ax xb).1.trans c
  have emp := List.length_eq_zero_iff.mp ((chosen_length p x).trans zero)
  rw [emp] at m
  contradiction

theorem one_test (ord : Sorted p) (lo : Starts B p)
    (owned : ∀ i ∈ p, f i = true → i.r ∈ A) (ab : a ≤ b) (bb : b ≤ B)
    (eq : (scan p a).count = (scan p b).count) (c : (scan p a).count = 1) :
    Witness p f A a b (finishTest p f (scan p a).last (scan p b).last) := by
  let test := fun i : Job =>
    f i && decide ((scan p a).last ≤ i.r) && decide (i.r ≤ (scan p b).last)
  change Witness _ _ _ _ _ ((p.find? test).map Job.r)
  cases s : p.find? test with
  | none =>
    intro x ax xb i chosenI
    have mid := (regular_scan ord lo).between ab bb eq ax xb
    obtain ⟨j, singleton, endtime⟩ := one_last (mid.1.trans c)
    have mem := (chosen_feasible p x).1 i chosenI
    rw [singleton, List.mem_singleton] at chosenI
    subst j
    have miss := List.find?_eq_none.mp s i mem
    have le : (scan p a).last ≤ i.r := by omega
    have ge : i.r ≤ (scan p b).last := by omega
    simpa [test, le, ge] using miss
  | some i =>
    have m := List.mem_of_find?_eq_some s
    have ok := List.find?_some s
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ok
    have mem := has_image (p := p) (owned i m ok.1.1)
    rw [final_one ord c ok.1.2] at mem
    exact ⟨by omega, mem, ok.1.2, ok.2⟩

end Interval.Retention
