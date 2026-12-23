module

public import Convolution.Chunks.Radix
public import Convolution.Wide.Enumeration

@[expose] public section
set_option autoImplicit false

/-! The direct algorithm divides outputs into contiguous groups.
A group may enumerate at most quota n cuts. -/

namespace MSSC.Chunks

def quota (n : Nat) := 2^(n/10) * peakRate n

theorem quota_min (n : Nat) : 2^n ≤ quota n :=
  Nat.le_trans (cube_peak n) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

theorem quota_pos (n : Nat) : 0 < quota n :=
  Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (quota_min n)

theorem quota_max (n : Nat) : quota n ≤ 3^n := by
  let j := n/10
  have e : n = 10*j+n%10 := by unfold j; omega
  have c := Nat.mul_le_mul (Nat.pow_le_pow_left
    (show 2*257998897^10 ≤ (3*100000000)^10 by decide) j)
    (Nat.pow_le_pow_left (show 257998897 ≤ 3*100000000 by decide) (n%10))
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,← e,
    Nat.mul_pow] at c
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 100000000) (n:=n))
  rw [quota,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) c

theorem quota_rate (n : Nat) : 3^n ≤ 3^10 * ((pace n+1) * quota n) := by
  let j := n/10
  have e : n = 10*j+n%10 := by unfold j; omega
  have c := Nat.mul_le_mul (Nat.pow_le_pow_left
    (show 3^10*100000000^10 ≤ 2*280873497^10 by decide) j)
    (Nat.pow_le_pow_left (show 100000000 ≤ 280873497 by decide) (n%10))
  rw [Nat.mul_pow,Nat.mul_pow 2,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
      Nat.mul_assoc,Nat.mul_assoc (2^j),← Nat.pow_add,← Nat.pow_add,← e] at c
  have v : 280873497^n < (rate n+1)*100000000^n := by
    unfold rate
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (Nat.lt_succ_self _)
  have w := Nat.le_trans c (Nat.mul_le_mul_left _ (Nat.le_of_lt v))
  rw [← Nat.mul_assoc] at w
  have hv : 3^(10*j) ≤ (pace n+1) * quota n := by
    apply Nat.le_trans (Nat.le_of_mul_le_mul_right w (Nat.pow_pos (by decide)))
    rw [quota,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (pace_lower _)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show n ≤ 10 + 10*j by omega))
    (by rw [Nat.pow_add]; exact Nat.mul_le_mul_left _ hv)

theorem quota_high {n b : Nat} (h : low n b = false) :
    quota n ≤ 4*(arity b * peakRate n) := by
  suffices he : 2^(n/10) ≤ 4*arity b from by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ he
  by_cases e : n ≤ 16
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show n/10 ≤ 2 by omega))
      (Nat.le_mul_of_pos_right _ (arity_pos _))
  have hb : 2^(n/3) ≤ b := by
    simp [low,show 16 < n by omega] at h; omega
  have lt : n/3 ≤ bits (b+1) := by
    have hh := Nat.le_trans (Nat.le_trans hb (Nat.le_succ _)) (bits_pow_bound _)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show n/10 ≤ bits (b+1)/3+1 by omega))
    (Nat.le_mul_of_pos_left _ (by decide))

end MSSC.Chunks
