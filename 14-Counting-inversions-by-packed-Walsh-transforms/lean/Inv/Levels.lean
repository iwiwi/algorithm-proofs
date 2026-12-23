module

public import Inv.Rows

@[expose] public section
namespace Inv

theorem total_mono {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [total_succ, total_succ]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem total_const (n x : Nat) : total n (fun _ => x) = n*x := by
  induction n with
  | zero => simp
  | succ n ih => rw [total_succ, ih, Nat.succ_mul]

theorem total_pairs (n : Nat) (f : Nat → Nat) :
    total (2*n) f = total n (fun i => f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, total_succ, total_succ (2*n), ih, total_succ n]
    omega

theorem total_pull (n : Nat) (f : Nat → Nat) (z : Nat) :
    total n (fun i => f i * z) = total n f * z := by
  induction n with
  | zero => simp
  | succ n ih => rw [total_succ, ih, total_succ, Nat.add_mul]

theorem total_prefix {f : Nat → Nat} {n j : Nat} (h : j ≤ n) :
    total j f ≤ total n f := by
  induction n with
  | zero => have : j = 0 := by omega
            simp [this]
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with hh|rfl
    · rw [total_succ]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
    · exact Nat.le_refl _

theorem total_tail (n : Nat) (f : Nat → Nat) :
    total (n+1) f = f 0 + total n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [total_succ]
  | succ n ih =>
    rw [total_succ (n+1), ih, total_succ n]
    omega

/-- Inversions still internal to the rows of a level. -/
def pending (xs : List Nat) (b a p : Nat) :=
  total p (fun j => count (row xs b a j))

/-- Inversions at a binary level with child digit capacity a. -/
def due (xs : List Nat) (b a p : Nat) :=
  total p (fun j => toll a (row xs b (a*2) j))

theorem pending_step (xs : List Nat) (b a p : Nat) (ha : 0 < a) :
    pending xs b (a*2) p = due xs b a p + pending xs b a (2*p) := by
  unfold pending due
  rw [total_pairs, ← total_add]
  apply total_congr
  intro j _
  rw [binary_row a, child_low _ _ _ _ ha, child_high _ _ _ _ ha, Nat.add_assoc]

@[simp] theorem pending_end (xs : List Nat) (b p : Nat) : pending xs b 1 p = 0 := by
  unfold pending
  have h : ∀ j, count (row xs b 1 j) = 0 := by
    intro j
    simp only [row_eq, Nat.mod_one, count_map_const]
  simp [h]

theorem pending_eq {xs : List Nat} {N P b a : Nat} (hx : xs.Perm (List.range N))
    (hb : 0 < b) (ha : 0 < a) (hN : P*(b*a) = N) :
    count (quotients xs b) = count (quotients xs (b*a)) + pending xs b a P :=
  strip_eq hb ha (fun _ hy => hN ▸ List.mem_range.mp (hx.mem_iff.mp hy))


theorem quotients_le {xs : List Nat} {N : Nat} (hx : xs.Perm (List.range N)) (b : Nat) :
    count (quotients xs b) ≤ N*N := by
  simpa [quotients, hx.length_eq] using count_le (quotients xs b)

@[simp] theorem quotients_one (xs : List Nat) : quotients xs 1 = xs := by simp [quotients]

theorem quotients_finish {xs : List Nat} {N : Nat} (hx : xs.Perm (List.range N)) :
    count (quotients xs N) = 0 := by
  have h : quotients xs N = xs.map (fun _ => 0) :=
    List.map_congr_left (fun _ hy => Nat.div_eq_of_lt (List.mem_range.mp (hx.mem_iff.mp hy)))
  rw [h, count_map_const]

end Inv
