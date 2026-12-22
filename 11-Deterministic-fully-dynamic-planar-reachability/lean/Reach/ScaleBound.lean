module
public import Reach.PhaseRun

@[expose] public section

/-! Uniform constants for word width, workspace and operation time. All powers are natural-number powers. -/
namespace Reach.Routine
open Word Model
variable {w s n t u i j k c a b p r D : Nat} {M N : Mem} {x y : Data} {d h : Term}
variable {o : Op n} {G : Graph n} {L : List (Fin n × Fin n)}

def coeff (D c k : Nat) := (D+450)*2^(c+k) + (D+450) + 2*(c+k) + c + 1

theorem coeff_pos (D c k : Nat) : 0 < coeff D c k := by unfold coeff; omega

theorem logs (n : Nat) : Alg.log n ≤ 2*logScale n ∧ Alg.log n ≤ (n+2)^2 := by
  have z := Nat.log2_self_le (n:=n+2) (by omega)
  have q := Nat.lt_two_pow_self (n:=(n+2).log2)
  have r : n+2 ≤ (n+2)^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have v : 2*(n+2) ≤ (n+2)^2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  unfold Alg.log logScale; omega

theorem factors (n c k : Nat) : Alg.factor n c * Alg.factor n k = Alg.factor n (c+k) :=
  (Nat.pow_add ..).symm

theorem top_factor (D c k n : Nat) :
    (D+450)*Alg.factor n (c+k) ≤ coeff D c k * logScale n ^ (c+k) := by
  have y := Nat.pow_le_pow_left (logs n).1 (c+k)
  rw [Nat.mul_pow] at y
  apply Nat.le_trans (Nat.mul_le_mul_left _ y)
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by unfold coeff; omega)

theorem words_fit (n c k D : Nat) (l : a ≤ coeff D c k) :
    Alg.words n a ≤ 2^(coeff D c k * logScale n) := by
  rw [Nat.mul_comm,Nat.pow_mul]
  exact Nat.le_trans (Alg.words_mono n l)
    (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=n+2))) _)

theorem wide_enough (D c k n : Nat) :
    (D+450)*Alg.factor n (c+k)*(n+2) ≤ 2^(coeff D c k * logScale n) := by
  apply Nat.le_trans _ (words_fit n c k D (a:=D+450+2*(c+k)+1) (by unfold coeff; omega))
  have a := Nat.le_of_lt (Alg.const_words n (D+450))
  have b := Nat.pow_le_pow_left (logs n).2 (c+k)
  rw [←Nat.pow_mul] at b
  unfold Alg.words
  rw [Nat.pow_succ,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul a b)

variable {P R : Nat → Nat}

theorem Scale.upper (q : Scale a b P R k) (D c n : Nat) :
    span D n c (P n) (R n) ≤ (D+450)*Alg.factor n (c+k)*(n+2) ∧
    400*epoch n c (P n) (R n) ≤ (D+450)*Alg.factor n (c+k)*(n+2) := by
  have u : epoch n c (P n) (R n) ≤ Alg.factor n (c+k)*(n+2) := by
    rw [epoch_eq,←factors,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (q.linear n)
  have t : n+2 ≤ epoch n c (P n) (R n) := by
    rw [epoch_eq]; exact Nat.le_trans (q.enough n) (Nat.le_mul_of_pos_left _ (Alg.factor_pos ..))
  have e := Nat.mul_le_mul_left (D+450) u
  rw [Nat.add_mul] at e
  have d : D ≤ D * epoch n c (P n) (R n) := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_assoc]
  unfold span top floorAt; omega

theorem Scale.time (q : Scale a b P R k) (D c n : Nat) :
    bound n a b (coeff D c k) (c+k) (allowance n c (R n)) := by
  have l : 450*Alg.factor n c*Alg.factor n k ≤ coeff D c k * logScale n ^ (c+k) := by
    rw [Nat.mul_assoc,factors]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (top_factor D c k n)
  unfold allowance tick bound
  rw [←Nat.mul_assoc,Nat.mul_pow]
  have e := Nat.mul_le_mul_left ((450*Alg.factor n c)^b) (q.power n)
  rw [←Nat.mul_assoc,←Nat.mul_pow (450*Alg.factor n c) (Alg.factor n k)] at e
  exact Nat.le_trans e (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l _))

end Reach.Routine
