module

public import RangeMode.Layout

@[expose] public section

/-! Weighted recurrences for online query time and permanent storage.
All inequalities are finite, over natural numbers. -/
namespace RangeMode.Thin
open Rule

def full (m r c : Nat) : Nat → Nat → Nat
  | t, 0 => rows m r t * cols m c t
  | 0, _+1 => 0
  | t+1, s+1 => privateCount m * full m r c t (s+1) + common m * full m r c t s

def factors (m r c : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _+1 => r+c
  | t+1, s+1 => privateCount m * factors m r c t (s+1) + common m * factors m r c t s

theorem breakdown (m r c t s : Nat) :
    slots m r c t s = full m r c t s + factors m r c t s := by
  induction t generalizing s with
  | zero => cases s <;> simp [slots, full, factors]
  | succ t ih =>
    cases s with
    | zero => simp [slots,full,factors]
    | succ s =>
      rw [slots,full,factors,ih,ih]
      grind

theorem factors_bound (m r c t s : Nat) :
    factors m r c t s ≤ (r+c) * (privateCount m + common m)^t := by
  induction t generalizing s with
  | zero => cases s <;> simp [factors]
  | succ t ih =>
    cases s with
    | zero => simp [factors]
    | succ s =>
      rw [factors, Nat.pow_succ]
      apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (ih (s+1)))
        (Nat.mul_le_mul_left _ (ih s)))
      exact Nat.le_of_eq (by grind)

theorem full_bound {m x : Nat} (ratio : common m * x ≤ privateCount m) (r c t s : Nat) :
    full m r c t s * x^s ≤ rows m r t * cols m c t * 2^t := by
  induction t generalizing s with
  | zero => cases s <;> simp [full]
  | succ t ih =>
    cases s with
    | zero =>
      rw [full, Nat.pow_zero, Nat.mul_one]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    | succ s =>
      let a := rows m r t * cols m c t * 2^t
      calc
        _ = privateCount m * (full m r c t (s+1) * x^(s+1)) +
            (common m*x) * (full m r c t s * x^s) := by
              rw [full,Nat.pow_succ x]; grind
        _ ≤ privateCount m * a + privateCount m * a :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih (s+1))) (Nat.mul_le_mul ratio (ih s))
        _ = _ := by
          dsimp only [a,privateCount]
          rw [rows_step, cols_step, Nat.pow_succ]
          grind

theorem leaves_pos (t s : Nat) : 0 < leaves t s := by
  induction t generalizing s with
  | zero => cases s <;> simp [leaves]
  | succ t ih =>
    cases s with
    | zero => simp [leaves]
    | succ s => rw [leaves]; exact Nat.lt_of_lt_of_le (ih _) (Nat.le_add_right _ _)

theorem leaves_weighted {q : Nat} (hq : 0 < q) (t s : Nat) :
    leaves t s * q^t ≤ q^s * (q+6)^t := by
  induction t generalizing s with
  | zero =>
    cases s <;> simp [leaves]
    exact Nat.one_le_pow _ _ hq
  | succ t ih =>
    cases s with
    | zero =>
      simp only [leaves,Nat.pow_zero,Nat.one_mul]
      exact Nat.pow_le_pow_left (by omega) _
    | succ s =>
      calc
        _ = q * (leaves t (s+1)*q^t) + (6*q)*(leaves t s * q^t) := by
          rw [leaves,Nat.pow_succ]; grind
        _ ≤ q * (q^(s+1)*(q+6)^t) + (6*q)*(q^s*(q+6)^t) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (Nat.mul_le_mul_left _ (ih _))
        _ = _ := by rw [Nat.pow_succ q, Nat.pow_succ (q+6)]; grind

theorem factor_growth (q n : Nat) (h : 6*n ≤ q) :
    (q+6)^n * (q-6*n) ≤ q^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 6*n ≤ q := by omega
    have hb : (q+6)*(q-6*(n+1)) ≤ (q-6*n)*q := by
      have e : q - 6*n = q - 6*(n+1) + 6 := by omega
      rw [e,Nat.add_mul,Nat.add_mul,Nat.mul_comm q]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 6 (by omega)) _
    rw [Nat.pow_succ (q+6), Nat.mul_assoc, Nat.pow_succ q (n+1)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hb)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (ih h1))

theorem doubling {q n : Nat} (hq : 0 < q) (h : 12*n ≤ q) :
    (q+6)^n ≤ 2*q^n := by
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    _ ≤ (q+6)^n * (2*(q-6*n)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * ((q+6)^n * (q-6*n)) := by grind
    _ ≤ 2 * q^(n+1) := Nat.mul_le_mul_left _ (factor_growth q n (by omega))
    _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]

theorem leaves_blocks {q n : Nat} (hq : 0 < q) (h : 12*n ≤ q) (s : Nat) :
    leaves (n*s) s ≤ (2*q)^s := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hq : 0 < q^(n*s))
  apply Nat.le_trans (leaves_weighted hq _ _)
  rw [Nat.pow_mul (q+6)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (doubling hq h) s))
  rw [Nat.mul_pow 2, Nat.mul_pow 2, Nat.pow_mul q]
  exact Nat.le_of_eq (by grind)

end RangeMode.Thin
