module
public import Reach.TermTest

@[expose] public section

/-! Uniform polynomial word bounds and polylogarithmic instruction factors. All exponents are natural numbers independent of the instance. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}

def base (n : Nat) := n+2
def log (n : Nat) := Model.logScale n + 1
def words (n c : Nat) := base n ^ c
def factor (n c : Nat) := log n ^ c

theorem large_log (n : Nat) : 2 ≤ log n := by unfold log Model.logScale; omega

theorem large_base (n : Nat) : 2 ≤ base n := by unfold base; omega

theorem base_pos (n : Nat) : 0 < base n := Nat.lt_of_lt_of_le (by decide) (large_base n)

theorem log_pos (n : Nat) : 0 < log n := Nat.lt_of_lt_of_le (by decide) (large_log n)

theorem factor_pos (n c : Nat) : 0 < factor n c := Nat.pow_pos (log_pos n)

theorem words_pos (n c : Nat) : 0 < words n c := Nat.pow_pos (base_pos n)

theorem const_factor (n c : Nat) : c < factor n c :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (large_log n) _)

theorem const_words (n c : Nat) : c < words n c :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (large_base n) _)

theorem factor_mono (n : Nat) (h : c ≤ d) : factor n c ≤ factor n d :=
  Nat.pow_le_pow_right (log_pos n) h

theorem words_mono (n : Nat) (h : c ≤ d) : words n c ≤ words n d :=
  Nat.pow_le_pow_right (base_pos n) h

def bill (n c t : Nat) := factor n c * (t+1)

theorem bill_pos (n c t : Nat) : 0 < bill n c t := Nat.mul_pos (factor_pos ..) (Nat.succ_pos _)

theorem billed (n c t : Nat) : t < bill n c t := Nat.le_mul_of_pos_left _ (factor_pos ..)

theorem bill_mono (n : Nat) (m : i ≤ j) (l : c ≤ d) : bill n c i ≤ bill n d j :=
  Nat.mul_le_mul (factor_mono n l) (Nat.succ_le_succ m)

theorem bill_double (n c t : Nat) : 2*bill n c t ≤ bill n (c+1) t := by
  unfold bill factor
  rw [Nat.pow_succ',←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (large_log n))

theorem bill_join (f : x ≤ bill n c i) (g : y ≤ bill n d j)
    (p : i ≤ k) (q : j ≤ k) (h : z ≤ x+y+1) : z ≤ bill n (max c d+2) k := by
  have a := Nat.le_trans f (bill_mono n p (Nat.le_max_left c d))
  have b := Nat.le_trans g (bill_mono n q (Nat.le_max_right c d))
  have l := bill_double n (max c d) k
  have r := bill_double n (max c d+1) k
  have w := bill_pos n (max c d) k
  change z ≤ bill n (max c d+1+1) k
  omega

theorem bill_nested (h : x ≤ bill n c i) (l : i ≤ bill n d j) :
    x ≤ bill n (c+d+1) j := by
  have t : bill n c i ≤ factor n c * bill n (d+1) j :=
    Nat.mul_le_mul_left _ (by have := bill_double n d j; have := bill_pos n d j; omega)
  apply Nat.le_trans (Nat.le_trans h t)
  exact Nat.le_of_eq (by simp only [bill,factor,Nat.pow_add,Nat.mul_assoc])

theorem words_double (n c : Nat) : 2*words n c ≤ words n (c+1) := by
  unfold words; rw [Nat.pow_succ']
  exact Nat.mul_le_mul_right _ (large_base n)

end Reach.Alg
