module

public import Two.Ordered

@[expose] public section

namespace Two.Ordered

/-! A ranking of the finite support, used only in the proof. No ranking
operation, array of keys or lookahead is part of the machine. -/

variable {α : Type} [LE α] [DecidableLE α]

def rank (xs : List α) (x : α) := xs.countP fun t => decide (t ≤ x)

@[simp] theorem rank_cons (t x : α) (xs : List α) :
    rank (t::xs) x = rank xs x + if t ≤ x then 1 else 0 := by
  simp [rank,List.countP_cons]

variable [Std.IsLinearOrder α]

theorem rank_mono {x y : α} (h : x ≤ y) (xs : List α) : rank xs x ≤ rank xs y := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    rw [rank_cons, rank_cons]
    by_cases g : a ≤ x
    · simp only [ite_eq_left g, ite_eq_left (Std.le_trans g h)]; omega
    · rw [ite_eq_right g]; omega

theorem rank_strict {x y : α} (h : ¬ x ≤ y) {xs : List α} (m : x ∈ xs) :
    rank xs y < rank xs x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [rank_cons, rank_cons]
    have r : y ≤ x := Std.le_total.resolve_left h
    rcases List.mem_cons.mp m with e|u
    · subst a
      rw [ite_eq_left (Std.le_refl _), ite_eq_right h]
      exact Nat.lt_succ_of_le (by simpa using rank_mono r xs)
    · have t := ih u
      by_cases g : a ≤ y
      · simp only [ite_eq_left g, ite_eq_left (Std.le_trans g r)]; omega
      · rw [ite_eq_right g]; omega

variable {x y : α} {xs : List α}

theorem rank_le (m : x ∈ xs) : rank xs x ≤ rank xs y ↔ x ≤ y :=
  ⟨fun u => Decidable.byContradiction fun h => Nat.not_le_of_lt (rank_strict h m) u,
   fun u => rank_mono u _⟩

theorem rank_eq (m : x ∈ xs) (n : y ∈ xs) : rank xs x = rank xs y ↔ x = y :=
  ⟨fun e => Std.le_antisymm ((rank_le m).mp (Nat.le_of_eq e)) ((rank_le n).mp (Nat.le_of_eq e.symm)),
    congrArg (rank xs)⟩

theorem rank_lt [LT α] [Std.LawfulOrderLT α] (m : y ∈ xs) : rank xs x < rank xs y ↔ x < y := by
  rw [← Nat.not_le,rank_le m,Std.not_le]

omit [Std.IsLinearOrder α] in
/-- A cut in a finite set either lies below every rank, or it agrees
on that set with the cut at a member of the alphabet. -/
theorem cut (xs : List α) (n : Nat) (l : List α) :
    (∀ x ∈ l, n < rank xs x) ∨
    ∃ t, rank xs t ≤ n ∧ ∀ x ∈ l, rank xs x ≤ n → rank xs x ≤ rank xs t := by
  induction l with
  | nil => exact .inl (by simp)
  | cons a l ih =>
    rcases ih with h|⟨t,b,h⟩
    · by_cases e : rank xs a ≤ n
      · refine .inr ⟨a,e,?_⟩
        intro x m v
        rcases List.mem_cons.mp m with rfl|q
        · exact Nat.le_refl _
        · exact (Nat.not_le_of_lt (h _ q) v).elim
      · exact .inl (by simp [Nat.lt_of_not_le e]; exact h)
    · by_cases e : rank xs a ≤ n ∧ rank xs t < rank xs a
      · refine .inr ⟨a,e.1,?_⟩
        intro x m v
        rcases List.mem_cons.mp m with rfl|q
        · exact Nat.le_refl _
        · exact Nat.le_trans (h _ q v) (Nat.le_of_lt e.2)
      · refine .inr ⟨t,b,?_⟩
        intro x m v
        rcases List.mem_cons.mp m with rfl|q
        · omega
        · exact h _ q v

end Two.Ordered
