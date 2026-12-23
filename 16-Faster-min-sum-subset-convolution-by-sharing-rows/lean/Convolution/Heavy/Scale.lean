module

public import Convolution.Heavy.Join

@[expose] public section
set_option autoImplicit false

/-! Three independent numerical tests for a digit of length lanes².
One uses work relative to peak, one covers the entire list of cuts,
and one bounds the per-mask overhead. -/

namespace MSSC.Heavy

def lanes (d : Nat) := 2^(d/9)
def stride (d : Nat) := lanes d * lanes d

theorem lanes_pos (d : Nat) : 0 < lanes d := Nat.pow_pos (by decide)
theorem stride_pos (d : Nat) : 0 < stride d := Nat.mul_pos (lanes_pos _) (lanes_pos _)
theorem lanes_le (d : Nat) : lanes d ≤ stride d := Nat.le_mul_of_pos_right _ (lanes_pos _)

theorem serial_le (d : Nat) : lanes d ≤ pace d := by
  apply (Nat.le_div_iff_mul_le (peak_positive d)).mpr
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  let j := d/9
  have e : d = 9*j+d%9 := by unfold j; omega
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.le_of_lt (show 2*257998897^9 < 280873497^9 by decide)) j)
    (Nat.pow_le_pow_left (show 257998897 ≤ 280873497 by decide) (d%9))
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,
    ← e] at h
  exact h

theorem all_le (d : Nat) : 3^d ≤ 3^9 * (stride d * peakRate d) := by
  let j := d/9
  have e : d = 9*j+d%9 := by unfold j; omega
  have h := Nat.pow_le_pow_left (Nat.le_of_lt (show 3^9 * 100000000^9 < 4*257998897^9 by decide)) j
  have ht : 3^(9*j) ≤ 4^j * (257998897^(9*j)/100000000^(9*j)+1) := by
    have hu : 257998897^(9*j) < (257998897^(9*j)/100000000^(9*j)+1)*100000000^(9*j) :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (Nat.lt_succ_self _)
    rw [Nat.mul_pow, Nat.mul_pow 4,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at h
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 100000000) (n:=9*j))
    rw [Nat.mul_assoc]
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.le_of_lt hu))
  have hu : 257998897^(9*j)/100000000^(9*j) ≤ peakRate d := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
    conv => lhs; rhs; rw [e,Nat.pow_add]
    rw [← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.div_mul_le_self _ _)
      (Nat.pow_le_pow_left (show 100000000 ≤ 257998897 by decide) (d%9)))
    rw [← Nat.pow_add,← e]; exact Nat.le_refl _
  have hv : 4^j = stride d := by
    rw [show 4=2*2 from rfl,Nat.mul_pow]; rfl
  rw [hv] at ht
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide) (show d ≤ 8+9*j by omega))
  rw [Nat.pow_add]
  have hh : 257998897^(9*j)/100000000^(9*j)+1 ≤ 3 * peakRate d := by
    have := peak_positive d; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans ht (Nat.mul_le_mul_left _ hh)))
  exact Nat.le_of_eq (by rw [Nat.pow_succ _ 8]; ac_rfl)

theorem width_le (d : Nat) : stride d ≤ 2^(d/3) := by
  rw [stride,lanes,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem space_le (d : Nat) : 2^d * 2^(d/3) ≤ peakRate d := by
  generalize d = n
  let j := n/3
  apply (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr
  have step : 2^4 * 100000000^3 ≤ 257998897^3 := by decide
  have n' : n = 3*j + n%3 := by unfold j; omega
  have lhs : 2^n * 2^j * 100000000^n =
      (2^4 * 100000000^3)^j * (2*100000000)^(n%3) := by
    rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,
      Nat.mul_mul_mul_comm (2^(4*j)),← Nat.pow_add,← Nat.pow_add,
      ← Nat.pow_add,← n',show n+j = 4*j+n%3 by omega]
  rw [lhs]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left step j)
    (Nat.pow_le_pow_left (show 2*100000000 ≤ 257998897 by decide) (n%3)))
    (by rw [← Nat.pow_mul,← Nat.pow_add,← n']; exact Nat.le_refl _)


theorem stride_shelf (d : Nat) : 2^d * stride d ≤ peakRate d :=
  Nat.le_trans (Nat.mul_le_mul_left _ (width_le d)) (space_le d)

theorem stride_short (d : Nat) : stride d ≤ 2^d :=
  Nat.le_trans (width_le d) (Nat.pow_le_pow_right (by decide) (by omega))

theorem cube_width (d : Nat) : 2^d * (stride d * lanes d) ≤ peakRate d := by
  have e : stride d * lanes d ≤ 2^(d/3) := by
    rw [stride,lanes,← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ e) (space_le d)

end MSSC.Heavy
