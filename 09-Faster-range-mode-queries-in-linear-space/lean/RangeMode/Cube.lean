module

public import RangeMode.Diagonal

@[expose] public section

/-! Counting on a finite product of alphabets. -/
namespace RangeMode.Mix
open Probe

theorem indicator {n j : Nat} (h : j < n) :
    total n (fun i => bit (decide (j = i))) = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases he : j = n
    · rw [total_eq_zero (fun i hi => by simp; omega)]
      simp [he,bit]
    · rw [ih (by omega)]
      simp [he,bit]

theorem injective_count {n m : Nat} {g : Nat → Bool} {key : Nat → Nat}
    (size : ∀ i < n, key i < m)
    (uniq : ∀ i < n, ∀ j < n, g i = true → g j = true → key i = key j → i = j) :
    total n (fun i => bit (g i)) ≤ m := by
  have he (i : Nat) (hi : i < n) : bit (g i) =
      total m (fun j => bit (g i && decide (key i = j))) := by
    cases hh : g i with
    | false => simp [bit,total_const]
    | true =>
      simp only [Bool.true_and]
      exact (indicator (size _ hi)).symm
  rw [total_congr he,total_flip]
  apply Nat.le_trans _ (Nat.le_of_eq (Nat.mul_one m))
  apply total_bound
  intro k _
  apply total_single
  intro i hi j hj a b
  simp at a b
  exact uniq _ hi _ hj a.1 b.1 (a.2.trans b.2.symm)

theorem weighted_injection {n : Nat} {f : Nat → Nat} (w : Nat → Nat)
    (h : ∀ i < n, f i < n) (hu : ∀ i j, f i = f j → i = j) :
    total n (fun i => w (f i)) ≤ total n w := by
  have he : ∀ i < n, w (f i) =
      total n (fun j => w j * bit (decide (f i = j))) := by
    intro i hi
    have aux (j : Nat) : w j * bit (decide (f i = j)) = w (f i) * bit (decide (f i = j)) := by
      by_cases e : f i = j
      · rw [e]
      · simp [e,bit]
    simp only [aux,total_scale,indicator (h i hi),Nat.mul_one]
  rw [total_congr he,total_flip]
  apply total_le
  intro j _
  rw [total_scale]
  have hb : total n (fun i => bit (decide (f i = j))) ≤ 1 := by
    apply total_single
    intro i _ k _ a b; simp at a b
    exact hu _ _ (a.trans b.symm)
  simpa using Nat.mul_le_mul_left (w j) hb

theorem sum_other (m : Nat) (w : Nat → Nat) :
    total (2^m) (fun i => w (other m i)) ≤ total (2^m) w := by
  apply weighted_injection w (fun _ hi => other_lt hi)
  intro i j he
  rw [← other_other m i,← other_other m j,he]

def cube (d : Nat) : Nat → (Data → Nat) → Nat
  | 0, f => f (fun _ => 0)
  | n+1, f => total d (fun x => cube d n (fun D => f (edit D n x)))

theorem cube_const (d n a : Nat) : cube d n (fun _ => a) = d^n*a := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    simp only [cube,ih,total_const,Nat.pow_succ]
    grind

theorem cube_le {d n : Nat} {f g : Data → Nat} (he : ∀ D, f D ≤ g D) :
    cube d n f ≤ cube d n g := by
  induction n generalizing f g with
  | zero => exact he _
  | succ n ih =>
    rw [cube,cube]
    exact total_le fun _ _ => ih fun _ => he _

theorem cube_add (d n : Nat) (f g : Data → Nat) :
    cube d n (fun D => f D + g D) = cube d n f + cube d n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [cube,ih,total_add]

theorem cube_scale (d n a : Nat) (f : Data → Nat) :
    cube d n (fun D => a*f D) = a*cube d n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [cube,ih,total_scale]

theorem cube_flip (d n m : Nat) (f : Data → Nat → Nat) :
    cube d n (fun D => total m (f D)) = total m (fun x => cube d n (fun D => f D x)) := by
  induction m with
  | zero => simp [total,cube_const]
  | succ m ih => simp only [total,cube_add,ih]

theorem edit_same (D : Data) (i x y : Nat) : edit (edit D i x) i y = edit D i y := by
  funext k; by_cases h : k = i <;> simp [edit,h]

/-- Overwriting one coordinate by a fresh uniform value preserves the
input distribution. We use integer counts throughout. -/
theorem resample {n i : Nat} (d : Nat) (f : Data → Nat) (hi : i < n) :
    cube d n (fun D => total d (fun x => f (edit D i x))) = d*cube d n f := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [cube,cube]
    by_cases he : n = i
    · subst i; simp only [edit_same,cube_flip,total_const]
    · rw [← total_scale]
      apply total_congr
      intro x _
      simp only [edits he]
      exact ih (fun D => f (edit D n x)) (by omega)

end RangeMode.Mix
