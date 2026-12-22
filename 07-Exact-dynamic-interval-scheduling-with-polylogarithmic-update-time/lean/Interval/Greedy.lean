module

public import Interval.Spec

@[expose] public section

/-!
The sequence in a block is sorted by finish. The band lemma needs the input
bound but neither uniqueness of endpoints nor distinct handles.
-/
namespace Interval

@[ext] structure Out where
  count : Nat
  last : Nat
deriving Repr, DecidableEq, Inhabited

def Out.add (p : Out) (n : Nat) : Out := ⟨n + p.count, p.last⟩

def scan : Pool → Nat → Out
  | [], x => ⟨0, x⟩
  | j :: js, x => if x ≤ j.l then (scan js j.r).add 1 else scan js x

def chosen : Pool → Nat → Pool
  | [], _ => []
  | j :: js, x => if x ≤ j.l then j :: chosen js j.r else chosen js x

abbrev Sorted (s : Pool) := s.Pairwise (fun i j => i.r ≤ j.r)
def Starts (b : Nat) (s : Pool) : Prop := ∀ i ∈ s, b ≤ i.r
def Ends (b : Nat) (s : Pool) : Prop := ∀ i ∈ s, i.r ≤ b

theorem scan_append (u v : Pool) (x : Nat) :
    scan (u ++ v) x = (scan v (scan u x).last).add (scan u x).count := by
  induction u generalizing x with
  | nil => simp [scan, Out.add]
  | cons j js ih =>
    simp only [List.cons_append, scan]
    split
    · rw [ih]
      simp [Out.add, Nat.add_assoc]
    · apply ih

theorem chosen_append (u v : Pool) (x : Nat) :
    chosen (u ++ v) x = chosen u x ++ chosen v (scan u x).last := by
  induction u generalizing x with
  | nil => simp [chosen, scan]
  | cons j js ih =>
    simp only [List.cons_append, chosen, scan]
    split
    · rw [ih]; rfl
    · apply ih

theorem chosen_length (s : Pool) (x : Nat) : (chosen s x).length = (scan s x).count := by
  induction s generalizing x with
  | nil => rfl
  | cons j js ih =>
    simp only [chosen, scan]
    split
    · simp [ih, Out.add, Nat.add_comm]
    · apply ih

theorem chosen_feasible (s : Pool) (x : Nat) : Feasible s x (chosen s x) := by
  induction s generalizing x with
  | nil => exact ⟨by simp [chosen], trivial⟩
  | cons j js ih =>
    rw [chosen]
    split
    next h =>
      refine ⟨?_, h, (ih j.r).2⟩
      intro i hi
      exact List.mem_cons.mpr ((List.mem_cons.mp hi).imp_right ((ih j.r).1 i))
    · exact ⟨fun i hi => List.mem_cons_of_mem _ ((ih x).1 i hi), (ih x).2⟩

theorem scan_last_ge (s : Pool) (x : Nat) : x ≤ (scan s x).last := by
  induction s generalizing x with
  | nil => exact Nat.le_refl x
  | cons j js ih =>
    rw [scan]
    split
    next h => exact Nat.le_trans h (Nat.le_trans (Nat.le_of_lt j.pos) (ih j.r))
    · apply ih

theorem scan_last_le {s : Pool} {x b : Nat} (se : Ends b s) (xb : x ≤ b) :
    (scan s x).last ≤ b := by
  induction s generalizing x with
  | nil => exact xb
  | cons j js ih =>
    have te : Ends b js := fun i hi => se i (List.mem_cons_of_mem _ hi)
    rw [scan]
    split
    · exact ih te (se j (by simp))
    · exact ih te xb

theorem scan_after {s : Pool} {x : Nat} (se : Ends x s) : scan s x = ⟨0, x⟩ := by
  induction s with
  | nil => rfl
  | cons j js ih =>
    have h := se j (by simp)
    have := j.pos
    rw [scan, ite_eq_right (show ¬x ≤ j.l by omega)]
    exact ih (fun i hi => se i (List.mem_cons_of_mem _ hi))

theorem scan_upper {s : Pool} (ord : Sorted s) (x : Nat) {xs : Pool}
    (h : Feasible s x xs) : xs.length ≤ (scan s x).count := by
  induction s generalizing x xs with
  | nil =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons i is => exact False.elim (List.not_mem_nil (h.1 i (by simp)))
  | cons j js ih =>
    obtain ⟨hfirst, st⟩ := List.pairwise_cons.mp ord
    rw [scan]
    split
    next hx =>
      cases xs with
      | nil => exact Nat.zero_le _
      | cons i is =>
        have ji : j.r ≤ i.r := by
          rcases List.mem_cons.mp (h.1 i (by simp)) with he | hin
          · simp [he]
          · exact hfirst i hin
        have ok : Fits j.r is := h.2.2.weaken ji
        have cap : Feasible js j.r is := by
          refine ⟨?_, ok⟩
          intro k hk
          rcases List.mem_cons.mp (h.1 k (List.mem_cons_of_mem _ hk)) with rfl | hj
          · exact False.elim (Nat.not_le_of_gt k.pos (ok.lower k hk))
          · exact hj
        have := ih st j.r cap
        simp only [Out.add, List.length_cons]
        omega
    next hx =>
      apply ih st x
      refine ⟨?_, h.2⟩
      intro i hi
      rcases List.mem_cons.mp (h.1 i hi) with eq | hin
      · exact False.elim (hx (eq ▸ h.2.lower i hi))
      · exact hin

theorem scan_optimal {s : Pool} (ord : Sorted s) (x : Nat) :
    Optimal s x (scan s x).count :=
  ⟨⟨chosen s x, chosen_feasible s x, chosen_length s x⟩, fun _ h => scan_upper ord x h⟩

/-- The two possible circular orders of the two executions. -/
def Band (p q : Out) : Prop :=
  (p.count = q.count ∧ p.last ≤ q.last) ∨
  (p.count = q.count + 1 ∧ q.last ≤ p.last)

theorem scan_band {s : Pool} {b : Nat} (ord : Sorted s) (lo : Starts b s)
    {x z : Nat} (xz : x ≤ z) (zb : z ≤ b) : Band (scan s x) (scan s z) := by
  induction s generalizing b x z with
  | nil => exact .inl ⟨rfl, xz⟩
  | cons j js ih =>
    obtain ⟨fj, st⟩ := List.pairwise_cons.mp ord
    have bj := lo j (by simp)
    have tl : Starts b js := fun i hi => lo i (List.mem_cons_of_mem _ hi)
    simp only [scan]
    by_cases hz : z ≤ j.l
    · rw [ite_eq_left hz, ite_eq_left (Nat.le_trans xz hz)]
      exact .inl ⟨rfl, Nat.le_refl _⟩
    rw [ite_eq_right hz]
    split
    · have alt := ih st (show Starts j.r js from fj) (Nat.le_trans zb bj) (Nat.le_refl _)
      simp only [Band, Out.add] at *
      omega
    · exact ih st tl xz zb

theorem scan_mono {s : Pool} {b : Nat} (ord : Sorted s) (lo : Starts b s)
    {x z : Nat} (xz : x ≤ z) (zb : z ≤ b) :
    (scan s z).count ≤ (scan s x).count ∧
    (scan s x).count ≤ (scan s z).count + 1 ∧
    ((scan s x).count = (scan s z).count → (scan s x).last ≤ (scan s z).last) := by
  have h := scan_band ord lo xz zb
  unfold Band at h
  omega

/-- An occurrence deletion. No claim about ties beyond this particular position. -/
theorem scan_delete (l : Pool) (j : Job) (r : Pool) (x : Nat) :
    ((scan (l ++ j :: r) x).count > 0 ∧
     (scan (l ++ j :: r) x).last = (scan r j.r).last) ∨
    (scan (l ++ j :: r) x = scan (l ++ r) x ∧
     chosen (l ++ j :: r) x = chosen (l ++ r) x) := by
  rw [scan_append, scan_append, chosen_append, chosen_append, scan, chosen]
  split
  · left
    exact ⟨by simp only [Out.add]; omega, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- The terminal of a path through a deleted job can still be witnessed by
starting at the removed finish in the new list. -/
theorem scan_ghost {l : Pool} {j : Job} (r : Pool) (h : Ends j.r l) :
    (scan (l ++ r) j.r).last = (scan r j.r).last := by
  rw [scan_append, scan_after h]; rfl

end Interval
