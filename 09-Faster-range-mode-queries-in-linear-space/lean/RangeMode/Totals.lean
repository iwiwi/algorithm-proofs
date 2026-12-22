module

public import RangeMode.Probes

@[expose] public section

/-! Small finite sums for the distributional decision-tree bound. -/
namespace RangeMode.Probe

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

def bit (b : Bool) : Nat := if b then 1 else 0

theorem bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> decide
theorem bit_eq {b : Bool} (h : b = true) : bit b = 1 := by rw [h]; rfl

theorem total_le {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem total_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    total n f = total n g := by
  exact Nat.le_antisymm (total_le fun i hi => Nat.le_of_eq (h i hi))
    (total_le fun i hi => Nat.le_of_eq (h i hi).symm)

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,total,ih]; omega

theorem total_const (n a : Nat) : total n (fun _ => a) = n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Nat.succ_mul]

theorem total_bound {n a : Nat} {f : Nat → Nat} (h : ∀ i < n, f i ≤ a) :
    total n f ≤ n*a := by rw [← total_const]; exact total_le h

theorem total_scale (n a : Nat) (f : Nat → Nat) :
    total n (fun i => a*f i) = a*total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,total,ih,Nat.mul_add]

theorem total_flip (n m : Nat) (f : Nat → Nat → Nat) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total,total_const]
  | succ n ih => simp only [total,ih,total_add]

theorem total_eq_zero {n : Nat} {f : Nat → Bool} (h : ∀ i < n, f i = false) :
    total n (fun i => bit (f i)) = 0 := by
  have he : ∀ i < n, bit (f i) = 0 := fun i hi => by rw [h i hi]; rfl
  rw [total_congr he,total_const,Nat.mul_zero]

theorem total_single {n : Nat} {f : Nat → Bool}
    (h : ∀ i < n, ∀ j < n, f i = true → f j = true → i = j) :
    total n (fun i => bit (f i)) ≤ 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [total]
    cases hn : f n with
    | false =>
      rw [show bit false = 0 from rfl, Nat.add_zero]
      exact ih fun i hi j hj => h i (by omega) j (by omega)
    | true =>
      have he : ∀ i < n, f i = false := by
        intro i hi
        cases hx : f i with
        | false => rfl
        | true => have := h i (by omega) n (by omega) hx hn; omega
      rw [total_eq_zero he]; decide

theorem total_mem (n : Nat) (xs : List Nat) :
    total n (fun i => bit (decide (i ∈ xs))) ≤ xs.length := by
  induction xs with
  | nil => simp [bit,total_const]
  | cons x xs ih =>
    have hu := total_single (n := n) (f := fun i => decide (i = x)) (by
      intro i hi j hj a b; simp at a b; omega)
    rw [List.length_cons]
    apply Nat.le_trans _ (Nat.add_le_add ih hu)
    rw [← total_add]
    apply total_le
    intro i _
    by_cases he : i = x <;> simp [he,bit]

theorem total_hits {D : Scheme} {z : Layout} (hz : z.Valid) (t : Nat)
    (miss : ∀ P ∈ D.family, detects P z = false) :
    total z.m (fun h => bit (D.hits t z h)) ≤ t+1 := by
  let xs := Tree.touched z.base t (D.plan z.base z.start z.stop)
  apply Nat.le_trans _ (Nat.le_trans (total_mem z.m xs) (Tree.touched_len _ _ _))
  apply total_le
  intro h hh
  cases he : D.hits t z h with
  | false => exact Nat.zero_le _
  | true =>
    have hx : h ∈ xs := Scheme.hit_touched hz hh miss he
    simp [hx]

end RangeMode.Probe
