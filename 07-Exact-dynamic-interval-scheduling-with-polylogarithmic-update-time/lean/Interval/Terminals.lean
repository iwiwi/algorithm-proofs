module

public import Interval.LinearPacking
public import Interval.Greedy

@[expose] public section

namespace Interval.Retention

def uniqueList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then uniqueList as else a :: uniqueList as

theorem mem_unique {α : Type} [DecidableEq α] {x : α} {l : List α} :
    x ∈ uniqueList l ↔ x ∈ l := by
  induction l with
  | nil => simp [uniqueList]
  | cons a as ih =>
    rw [uniqueList]
    split
    next contained =>
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun z => z.elim (fun eq => eq.symm ▸ contained) id⟩
    · rw [List.mem_cons, List.mem_cons, ih]

theorem deduplicated {α : Type} [DecidableEq α] (l : List α) :
    (uniqueList l).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a as ih =>
    rw [uniqueList]
    split
    · exact ih
    next fresh => exact List.nodup_cons.mpr ⟨fun m => fresh (mem_unique.mp m), ih⟩

theorem distinct_le {α : Type} {s t : List α} (nd : s.Nodup) (sub : s ⊆ t) :
    s.length ≤ t.length := by
  induction s generalizing t with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    obtain ⟨l,r,rfl⟩ := List.append_of_mem (sub (List.mem_cons_self ..))
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have u : is ⊆ l ++ r := by
      intro j hj
      have w := sub (List.mem_cons_of_mem _ hj)
      rw [List.mem_append, List.mem_cons] at w
      rw [List.mem_append]
      exact w.imp_right (fun h => h.elim (fun eq => False.elim (fresh (eq ▸ hj))) id)
    have bound := ih rest u
    simp only [List.length_append, List.length_cons] at bound ⊢
    omega

/-- All output times, used only for the proof. -/
def terminals (p : Pool) (b : Nat) : List Nat :=
  uniqueList ((List.range (b+1)).map fun x => (scan p x).last)

def high (p : Pool) : Prop := 2 ≤ (scan p 0).count

instance (p : Pool) : Decidable (high p) := inferInstanceAs (Decidable (2 ≤ (scan p 0).count))

variable {x y b c : Nat} {p l r : Pool}

theorem terminal_iff : y ∈ terminals p b ↔ ∃ x, x ≤ b ∧ (scan p x).last = y := by
  simp [terminals, mem_unique, Nat.lt_succ_iff]

theorem last_event (p : Pool) (x : Nat) :
    ((scan p x).count = 0 ∧ (scan p x).last = x) ∨
    (scan p x).last ∈ p.map Job.r := by
  induction p generalizing x with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons j js ih =>
    rw [scan, List.map_cons, List.mem_cons]
    split
    · exact .inr ((ih j.r).imp_left And.right)
    · exact (ih x).imp_right Or.inr

theorem terminal_bound (ord : Sorted p) (lo : Starts b p) (h : high p) :
    (terminals p b).length ≤ p.length := by
  have sub : terminals p b ⊆ p.map Job.r := by
    intro y hy
    obtain ⟨z, zb, rfl⟩ := terminal_iff.mp hy
    rcases last_event p z with no | yes
    · have le := scan_mono ord lo (Nat.zero_le _) zb
      unfold high at h
      omega
    · exact yes
  simpa only [List.length_map] using! distinct_le (deduplicated _) sub

theorem terminals_left (l r : Pool) (b : Nat) :
    (terminals (l++r) b).length ≤ (terminals l b).length := by
  have sub : terminals (l++r) b ⊆ (terminals l b).map (fun z => (scan r z).last) := by
    intro y hy
    obtain ⟨x, xb, rfl⟩ := terminal_iff.mp hy
    exact List.mem_map.mpr ⟨(scan l x).last, terminal_iff.mpr ⟨x,xb,rfl⟩,
      by rw [scan_append]; rfl⟩
  simpa only [List.length_map] using! distinct_le (deduplicated _) sub

theorem terminals_right (le : Ends c l) (bc : b ≤ c) :
    (terminals (l++r) b).length ≤ (terminals r c).length := by
  apply distinct_le (deduplicated _)
  intro y hy
  obtain ⟨x, xb, rfl⟩ := terminal_iff.mp hy
  rw [scan_append]
  exact terminal_iff.mpr ⟨_, scan_last_le le (Nat.le_trans xb bc), rfl⟩

/-- Loading a superset of events can only raise the greedy count. -/
theorem count_le {q : Pool} (sub : p ⊆ q) (ord : Sorted q) (x : Nat) :
    (scan p x).count ≤ (scan q x).count := by
  have h := chosen_feasible p x
  rw [← chosen_length]
  exact scan_upper ord x ⟨fun i m => sub (h.1 i m), h.2⟩

theorem low_children (o : Sorted (l++r)) (h : ¬ high (l++r)) :
    ¬ high l ∧ ¬ high r := by
  exact ⟨fun t => h (Nat.le_trans t (count_le (fun _ m => List.mem_append_left _ m) o 0)),
    fun t => h (Nat.le_trans t (count_le (fun _ m => List.mem_append_right _ m) o 0))⟩

end Interval.Retention
