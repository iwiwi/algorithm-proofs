module

public import Convolution.Digits.Witness

@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 3200000

/-! For short inputs, a fixed depth absorbs the arity into the
difference between two strictly separated exponential bounds. -/

namespace MSSC.Heavy

def blockIndex : Nat := 33554431

theorem time_test : 1000034*280873497^4096 < 1000000*280873500^4096 := by decide +kernel

theorem peak_test : 1000034*257998897^4096 < 1000000*257998900^4096 := by decide +kernel

theorem transfer {x y c : Nat} (he : 1000034*x^c < 1000000*y^c) :
    2*x^(c*24576) < y^(c*24576) := by
  have h := Nat.pow_lt_pow_left he (by decide : 24576 ≠ 0)
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at h
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt
    (show 1000000^24576*(2*x^(c*24576)) ≤ 1000034^24576*x^(c*24576) by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)) h)

def stagesOf (n : Nat) := n/(4096*24576)

theorem spread_out {x y : Nat} (n : Nat) (hxy : x ≤ y)
    (h : 1000034*x^4096 < 1000000*y^4096) :
    2^stagesOf n * x^n ≤ y^n := by
  have h₁ : 2^stagesOf n * x^((4096*24576)*stagesOf n) ≤ y^((4096*24576)*stagesOf n) := by
    rw [Nat.pow_mul x (4096*24576) _,Nat.pow_mul y (4096*24576) _,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.le_of_lt (transfer h)) _
  have hh : 4096*24576*stagesOf n ≤ n := Nat.mul_div_le ..
  generalize stagesOf n = i at *
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hh
  rw [ha,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left hxy _)

theorem little (n b : Nat) :
    multiplier blockIndex n b ≤ 8 * 2^stagesOf n := by
  unfold multiplier
  split
  · rename_i h
    have hm := bits_mono (show b+1 ≤ 2^(n/3) from h)
    rw [bits,bits,Nat.log2_two_pow] at hm
    change bits (b+1) ≤ n/3+2 at hm
    rw [arity,show 8 = 2^3 by decide,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold blockIndex stagesOf
    omega
  · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

def quotient (x n : Nat) := x^n / 100000000^n

theorem adjusted {x y : Nat} (n b : Nat) (hx : 100000000 ≤ x) (hxy : x ≤ y)
    (h : 1000034*x^4096 < 1000000*y^4096) :
    multiplier blockIndex n b * (quotient x n + 1) ≤ 16 * (quotient y n + 1) := by
  have ha : 2^stagesOf n * quotient x n ≤ quotient y n := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)) (spread_out n hxy h)
  have hp : 1 ≤ quotient x n := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
    rw [Nat.one_mul]
    exact Nat.pow_le_pow_left hx _
  apply Nat.le_trans (Nat.mul_le_mul (little n b)
    (show quotient x n + 1 ≤ 2 * quotient x n by omega))
  rw [Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul_left 16 (Nat.le_trans ha (Nat.le_succ _))

theorem packed_length (n b : Nat) : n+b+1 ≤ (n+1)*(b+1) := by
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem meter_length (n b : Nat) :
    meter n b + 2 ≤ (n+bits (b+1)+2)^2 := by
  have hu : n+b+1 ≤ 2^(n+bits (b+1)) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (packed_length n b) (Nat.mul_le_mul Nat.lt_two_pow_self (bits_pow_bound _))
  have hb := bits_mono hu
  rw [bits,bits,Nat.log2_two_pow] at hb
  change bits (n+b+1) ≤ n+bits (b+1)+2 at hb
  unfold meter
  rw [Nat.pow_two]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show 2 ≤ n+bits (b+1)+2 by omega))
  omega

theorem absorb {x y : Nat} (d n b : Nat) (hx : 100000000 ≤ x) (hxy : x ≤ y)
    (h : 1000034*x^4096 < 1000000*y^4096) :
    (meter n b+2)^d*(weight blockIndex n (n+b)*(quotient x n+1)) ≤
      (n+bits (b+1)+2)^(2*d+5)*((b+1)*(quotient y n+1)) := by
  let t := n+bits (b+1)+2
  have hn : n+1 ≤ t := by unfold t; omega
  have hp : 16 ≤ t^4 := Nat.pow_le_pow_left (show 2 ≤ t by unfold t; omega) 4
  have hb := Nat.le_trans (packed_length n b) (Nat.mul_le_mul_right _ hn)
  rw [weight,Nat.mul_assoc (n+b+1)]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (meter_length n b) _)
    (Nat.mul_le_mul hb (adjusted n (n+b) hx hxy h)))
  have h₁ := Nat.mul_le_mul_left ((t^2)^d) (Nat.mul_le_mul_left (t*(b+1))
    (Nat.mul_le_mul_right (quotient y n+1) hp))
  apply Nat.le_trans h₁
  change _ ≤ t^(2*d+5)*((b+1)*(quotient y n+1))
  rw [Nat.pow_add,← Nat.pow_mul,show t^5 = t^4*t from Nat.pow_succ _ _]
  exact Nat.le_of_eq (by ac_rfl)

end MSSC.Heavy
