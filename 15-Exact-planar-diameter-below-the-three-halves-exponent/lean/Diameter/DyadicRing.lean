module

public import Diameter.CycleTable

@[expose] public section

/-!
# Dyadic runs around a face

Ring d has stride the largest power of two at most d, using
stride one at depth zero. It is present up to depth floor(L/2).
All indices refer to occurrences in the original face.
-/

namespace Diameter.Padding

open CycleRanks

def stride (d : Nat) := 2^d.log2
def width (L d : Nat) := (L-1)/stride d+1
def ratio (d : Nat) := if (d+1).log2 = d.log2 then 1 else 2
def upper (d i : Nat) := i / ratio d
def last (L d j : Nat) := min ((j+1)*ratio d) (width L d) - 1

variable {L d i j : Nat}

theorem stride_pos (d : Nat) : 0 < stride d := Nat.pow_pos (by decide)
theorem stride_le (d : Nat) : stride d ≤ d+1 := by
  cases d with
  | zero => decide
  | succ d => exact Nat.le_succ_of_le (Nat.log2_self_le (by omega))

theorem factor (d : Nat) : stride (d+1) = stride d * ratio d := by
  have b : d.log2 ≤ (d+1).log2 := Carve.logmono (by omega)
  have t : d < 2^(d.log2+1) := Nat.lt_log2_self
  have m := Carve.logmono (show d+1 ≤ 2^(d.log2+1) by omega)
  rw [Nat.log2_two_pow] at m
  unfold ratio stride
  split
  next e => rw [e,Nat.mul_one]
  next e => rw [show (d+1).log2 = d.log2+1 by omega,Nat.pow_succ]

theorem ratio_cases (d : Nat) : ratio d = 1 ∨ ratio d = 2 := by
  unfold ratio;split <;> simp

theorem width_zero (L : Nat) (p : 0 < L) : width L 0 = L := by
  simp [width,stride]; omega

theorem width_pos (L d : Nat) : 0 < width L d := Nat.succ_pos _

theorem index_iff (p : 0 < L) : i < width L d ↔ i*stride d < L := by
  rw [width,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (stride_pos _)]
  omega

theorem width_two (p : 2 ≤ L) (b : d ≤ L/2) : 2 ≤ width L d := by
  apply (index_iff (i:=1) (by omega : 0 < L)).mpr
  rw [Nat.one_mul]
  cases d with
  | zero => simp [stride]; omega
  | succ d =>
    have := Nat.log2_self_le (by omega : d+1 ≠ 0)
    unfold stride
    omega

theorem width_up (L d : Nat) : width L (d+1) = (width L d-1)/ratio d+1 := by
  rw [width,width,Nat.add_sub_cancel,Nat.div_div_eq_div_mul,factor]

theorem rolled (e : i < width L d) : roll (width L d) i < width L d := by
  unfold roll
  split <;> omega

theorem turn_ne (b : 2 ≤ width L d) (e : i < width L d) :
    roll (width L d) i ≠ i := by
  unfold roll
  split <;> omega

theorem up_lt (e : i < width L d) : upper d i < width L (d+1) := by
  rw [upper,width_up]
  rcases ratio_cases d with p|p <;> rw [p] <;> omega

theorem last_lt (L d j : Nat) : last L d j < width L d := by
  have := width_pos L d
  unfold last
  omega

theorem upper_last (e : j < width L (d+1)) : upper d (last L d j) = j := by
  rw [width_up] at e
  have := width_pos L d
  unfold upper last
  rcases ratio_cases d with p|p <;> simp only [p] at e ⊢ <;> omega

theorem after (e : i < width L d) (q : i = last L d (upper d i)) :
    upper d (roll (width L d) i) = roll (width L (d+1)) (upper d i) := by
  rw [width_up]
  unfold roll upper last at *
  rcases ratio_cases d with p|p <;> simp only [p] at q ⊢ <;> split <;> split <;> omega

theorem same (e : i < width L d) (q : i ≠ last L d (upper d i)) :
    upper d (roll (width L d) i) = upper d i := by
  unfold roll upper last at *
  rcases ratio_cases d with p|p <;> simp only [p] at q ⊢ <;> split <;> omega

theorem start_le (d i : Nat) : upper d i * stride (d+1) ≤ i * stride d := by
  rw [factor,Nat.mul_comm (stride d),←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)

theorem start_lt (d i : Nat) :
    i * stride d < upper d i * stride (d+1) + stride (d+1) := by
  have z : i < (upper d i+1)*ratio d := by
    have p : 0 < ratio d := by rcases ratio_cases d with h|h <;> omega
    exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  rw [←Nat.succ_mul,factor,Nat.mul_comm (stride d),←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right z (stride_pos _)

end Diameter.Padding
