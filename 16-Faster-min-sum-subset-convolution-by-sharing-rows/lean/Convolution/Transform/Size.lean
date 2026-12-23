module

public import Convolution.Transform.Gather

@[expose] public section
set_option autoImplicit false

/-! Parameters for one level of cyclic multiplication. An internal
node of length N creates shorter problems of total length 4N. A
power of the input exponent pays for this geometric overhead. -/

namespace MSSC.Shifts

def low (p : Nat) := p/2
def high (p : Nat) := p-low p
def next (p : Nat) := low p + 2
def height (p : Nat) := 2^high p
def length (p : Nat) := 2^low p
def width (p : Nat) := 2^next p
def stride (p : Nat) := 2^(next p - high p)

theorem dims (p : Nat) : height p * length p = 2^p := by
  rw [height,length,← Nat.pow_add]
  unfold high low
  rw [Nat.sub_add_cancel (Nat.div_le_self ..)]

theorem shorter (p : Nat) (h : 6 ≤ p) : next p < p := by unfold next low; omega
theorem stride_eq (p : Nat) : 2^high p * stride p = width p := by
  rw [stride,width,← Nat.pow_add]
  unfold next low high low
  congr 1
  omega

theorem width_eq (p : Nat) : width p = 2*(2*length p) := by
  rw [width,next,Nat.pow_succ',Nat.pow_succ',length]

theorem area_eq (p : Nat) : height p * width p = 4 * 2^p := by
  rw [width_eq,← dims p]
  change _ = (2*2) * _
  ac_rfl

def units (p : Nat) := (p+1)^10 * 2^p

theorem units_le (p : Nat) : 2^p ≤ units p :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))

theorem level (p : Nat) (h : 6 ≤ p) : height p * units (next p) ≤ units p := by
  have e : 7 * (next p+1) ≤ 6 * (p+1) := by unfold next low; omega
  have e' : 4*(next p+1)^10 ≤ (p+1)^10 := by
    have lt := Nat.pow_le_pow_left e 10
    rw [Nat.mul_pow,Nat.mul_pow] at lt
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 6^10 by decide)
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 6^10*4 ≤ 7^10)) lt
  change height p * ((next p+1)^10 * width p) ≤ (p+1)^10 * 2^p
  rw [Nat.mul_left_comm,area_eq,← Nat.mul_assoc,Nat.mul_comm _ 4]
  exact Nat.mul_le_mul_right _ e'

/-- Each child receives at most the product of the modulus-free array
height and the previous input bound. -/
def limit (cap p : Nat) := 2^(cap + (cap-p)*cap)

theorem expand_limit {p cap : Nat} (h : 6≤p) (hp : p≤cap) :
    height p * limit cap p ≤ limit cap (next p) := by
  unfold height limit
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have ht := shorter p h
  have w := Nat.mul_le_mul_right cap (show cap-p+1≤cap-next p by omega)
  rw [Nat.add_mul,Nat.one_mul] at w
  unfold high
  omega

end MSSC.Shifts
