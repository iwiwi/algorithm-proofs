module
public import Two.Frontier.Tier

@[expose] public section
namespace Two

/-- Inclusive at the upper end only. -/
def portion (i : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => if i ≤ j then portion i f j + f (j+1) else 0

variable {i j k n : Nat} {f g : Nat → Nat}

theorem portion_nil (e : j ≤ i) (f : Nat → Nat) : portion i f j = 0 := by
  cases j with
  | zero => rfl
  | succ j => rw [portion,ite_eq_right (by omega)]

theorem portion_self (i : Nat) (f : Nat → Nat) : portion i f i = 0 :=
  portion_nil (Nat.le_refl _) _

theorem portion_succ (f : Nat → Nat) (e : i ≤ j) :
    portion i f (j+1) = portion i f j+f (j+1) := by rw [portion,ite_eq_left e]

theorem portion_split (f : Nat → Nat) (e : i ≤ j) (t : j ≤ k) :
    portion i f k = portion i f j + portion j f k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le t
  induction n with
  | zero => rw [Nat.add_zero,portion_self,Nat.add_zero]
  | succ n ih =>
    have a := Nat.le_add_right j n
    rw [Nat.add_succ,portion_succ _ (Nat.le_trans e a),portion_succ _ a,ih a,Nat.add_assoc]

theorem portion_cons (f : Nat → Nat) (e : i < j) :
    portion i f j = f (i+1)+portion (i+1) f j := by
  rw [portion_split f (Nat.le_succ i) e,portion_succ _ (Nat.le_refl i),
    portion_self,Nat.zero_add]

theorem portion_mem (f : Nat → Nat) (e : i < j) (t : j ≤ k) :
    f j ≤ portion i f k := by
  cases j with
  | zero => omega
  | succ j =>
    rw [portion_split f (Nat.le_of_lt e) t,portion_succ _ (by omega : i ≤ j)]
    omega

theorem portion_le (h : ∀ t, i < t → t ≤ j → f t ≤ g t) :
    portion i f j ≤ portion i g j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i ≤ j
    · rw [portion_succ _ e,portion_succ _ e]
      exact Nat.add_le_add (ih fun t a b => h t a (by omega)) (h _ (by omega) (Nat.le_refl _))
    · rw [portion_nil (by omega : j+1 ≤ i)]; exact Nat.zero_le _

theorem portion_eq (h : ∀ t, i < t → t ≤ j → f t = g t) :
    portion i f j = portion i g j :=
  Nat.le_antisymm (portion_le (fun t a b => Nat.le_of_eq (h t a b)))
    (portion_le (fun t a b => Nat.le_of_eq (h t a b).symm))

theorem portion_add (i : Nat) (f g : Nat → Nat) (j : Nat) :
    portion i (fun x => f x+g x) j = portion i f j+portion i g j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [portion,portion,portion]
    split <;> omega

theorem portion_mul (i v : Nat) (f : Nat → Nat) (j : Nat) :
    portion i (fun x => v*f x) j = v*portion i f j := by
  induction j with
  | zero => simp [portion]
  | succ j ih =>
    rw [portion,portion]
    split <;> simp [*,Nat.mul_add]

theorem portion_const (i n j : Nat) :
    portion i (fun _ => n) j = (j-i)*n := by
  induction j with
  | zero => simp [portion]
  | succ j ih =>
    rw [portion]
    split
    · rw [ih,show j+1-i=j-i+1 by omega,Nat.succ_mul]
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_mul]

theorem portion_zero (i j : Nat) : portion i (fun _ => 0) j = 0 := by
  rw [portion_const,Nat.mul_zero]

theorem portion_bound (h : ∀ t, i < t → t ≤ j → f t ≤ n) :
    portion i f j ≤ j*n := by
  have t := portion_le (g:=fun _ => n) h
  rw [portion_const] at t
  exact Nat.le_trans t (Nat.mul_le_mul_right _ (Nat.sub_le ..))

theorem portion_increase (e : i ≤ j) (f : Nat → Nat) (k : Nat) :
    portion j f k ≤ portion i f k := by
  by_cases t : j ≤ k
  · rw [portion_split _ e t]; exact Nat.le_add_left ..
  rw [portion_nil (by omega : k ≤ j)]
  exact Nat.zero_le _

theorem portion_leadd (h : ∀ t, i < t → t ≤ j → f t+g t ≤ n) :
    portion i f j + portion i g j ≤ j*n := by
  rw [←portion_add]; exact portion_bound h

end Two
