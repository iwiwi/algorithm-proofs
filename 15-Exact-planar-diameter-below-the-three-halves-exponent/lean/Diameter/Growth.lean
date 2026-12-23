module

public import Std

@[expose] public section

/-!
# Bounding explicit operation counts

Products add degrees. A sum adds one to their maximum. The optional
size factor can occur in at most one factor of each product.
-/

namespace Diameter.Growth

def base (k : Nat) := k+1024

def Scalar (k x d : Nat) := x ≤ base k ^ d
def Linear (k h x d : Nat) := x ≤ base k ^ d * h

variable {k x y a b h d : Nat}

theorem raise (p : Scalar k x a) (r : a ≤ d) : x ≤ base k ^ d :=
  Nat.le_trans p (Nat.pow_le_pow_right (by unfold base; omega) r)

theorem expand (p : Linear k h x a) (r : a ≤ d) : x ≤ base k ^ d * h :=
  Nat.le_trans p (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold base; omega) r))

namespace Scalar

theorem lit (q : x ≤ 1024) : Scalar k x 1 := by simp [Scalar,base]; omega

theorem self : Scalar k k 1 := by simp [Scalar,base]

theorem sum (p : Scalar k x a) (q : Scalar k y b) : Scalar k (x+y) (max a b+1) := by
  rw [Scalar,Nat.pow_succ]
  refine Nat.le_trans (Nat.add_le_add (raise p (Nat.le_max_left a b))
    (raise q (Nat.le_max_right a b))) ?_
  rw [←Nat.mul_two]
  exact Nat.mul_le_mul_left _ (by unfold base; omega)

theorem prod (p : Scalar k x a) (q : Scalar k y b) : Scalar k (x*y) (a+b) := by
  rw [Scalar,Nat.pow_add]
  exact Nat.mul_le_mul p q

end Scalar

namespace Linear

theorem top (q : x ≤ h) : Linear k h x 0 := by simpa [Linear] using q

theorem const (pos : 0 < h) (p : Scalar k x a) : Linear k h x a :=
  Nat.le_trans p (Nat.le_mul_of_pos_right _ pos)

theorem sum (p : Linear k h x a) (q : Linear k h y b) :
    Linear k h (x+y) (max a b+1) := by
  rw [Linear,Nat.pow_succ]
  refine Nat.le_trans (Nat.add_le_add (expand p (Nat.le_max_left a b))
    (expand q (Nat.le_max_right a b))) ?_
  rw [←Nat.add_mul,←Nat.mul_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold base; omega))

theorem prod (p : Linear k h x a) (q : Scalar k y b) : Linear k h (x*y) (a+b) := by
  rw [Linear,Nat.pow_add,Nat.mul_right_comm _ _ h]
  exact Nat.mul_le_mul p q

theorem times (p : Scalar k x a) (q : Linear k h y b) : Linear k h (x*y) (a+b) := by
  rw [Linear,Nat.pow_add,Nat.mul_assoc]
  exact Nat.mul_le_mul p q

end Linear
end Diameter.Growth

syntax "scalar_count" : tactic
macro_rules
  | `(tactic| scalar_count) =>
  `(tactic| first
    | exact Diameter.Growth.Scalar.self
    | with_reducible assumption
    | (apply Diameter.Growth.Scalar.lit; decide)
    | (with_reducible apply Diameter.Growth.Scalar.sum <;> scalar_count)
    | (with_reducible apply Diameter.Growth.Scalar.prod <;> scalar_count))

syntax "linear_count" : tactic
macro_rules
  | `(tactic| linear_count) =>
  `(tactic| first
    | with_reducible assumption
    | (apply Diameter.Growth.Linear.top; first | with_reducible exact Nat.le_refl _ | with_reducible assumption)
    | (apply Diameter.Growth.Linear.const; with_reducible assumption; apply Diameter.Growth.Scalar.lit; decide)
    | (with_reducible apply Diameter.Growth.Linear.sum <;> linear_count)
    | (with_reducible apply Diameter.Growth.Linear.times; scalar_count; linear_count)
    | (with_reducible apply Diameter.Growth.Linear.prod; linear_count; scalar_count)
    | (apply Diameter.Growth.Linear.const; with_reducible assumption; scalar_count))
