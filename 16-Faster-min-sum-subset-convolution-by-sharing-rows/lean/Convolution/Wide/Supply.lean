module

public import Convolution.Wide.Reduction

@[expose] public section
set_option autoImplicit false

/-! A list of more than twice the possible number of distinct prime
divisors, with upper endpoint linear up to logarithms in the bit bound. -/

namespace MSSC.Wide

def width (b : Nat) := bits (b+2) + 2 * bits (bits (b+2)) + 10
def top (b : Nat) := 2^width b
def pool (b : Nat) := primes (top b)

theorem top_pos (b : Nat) : 0 < top b := Nat.pow_pos (by decide)

theorem pool_le (b : Nat) : (pool b).length ≤ top b :=
  Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)

theorem width_le (b : Nat) : width b ≤ 10 * bits (b+2) := by
  have := Nat.log2_le_self (bits (b+2))
  have h : 2 ≤ bits (b+2) := Nat.le_add_left ..
  unfold width
  change bits (b+2) + 2*((bits (b+2)).log2+2) + 10 ≤ _
  omega

theorem room (b : Nat) : 2*(width b*width b*((b+2)*2)) < top b := by
  let h := bits (b+2)
  have hx : 0 < h := by unfold h bits; omega
  calc
    _ ≤ 2*(10*h*(10*h)*((b+2)*2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (width_le b) (width_le b)))
    _ = (b+2)*h^2*400 := by rw [Nat.pow_two,show 400 = (2:Nat)*10*10*2 by decide]; ac_rfl
    _ < (b+2)*h^2*1024 := Nat.mul_lt_mul_of_pos_left (by decide)
      (Nat.mul_pos (by omega) (Nat.pow_pos hx))
    _ ≤ 2^h*(2^bits h)^2*1024 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (bits_pow_bound _) (Nat.pow_le_pow_left (bits_pow_bound _) _))
    _ = top b := by
      rw [top,width,Nat.pow_add,Nat.pow_add,Nat.mul_comm 2 (bits (bits (b+2))),Nat.pow_mul]

theorem pool_size (b : Nat) : (b+2)*2 ≤ (pool b).length := by
  have p : 0 < width b := by unfold width; omega
  exact Nat.le_of_mul_le_mul_left (count_primes _ _ (room b)) (Nat.mul_pos p p)

theorem pool_pos (b : Nat) : 0 < (pool b).length := Nat.lt_of_lt_of_le (by omega) (pool_size b)

theorem pow_bits_upper {t : Nat} (p : 0 < t) : 2^bits t ≤ t*4 := by
  rw [bits,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt p))

theorem top_bound (b : Nat) : top b ≤ (b+2)*(65536 * bits (b+2)^2) := by
  let h := bits (b+2)
  have p : 0 < h := by unfold h bits; omega
  rw [top,width,Nat.pow_add,Nat.pow_add,Nat.mul_comm 2 (bits (bits (b+2))),Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (pow_bits_upper (show 0 < b+2 by omega)) (Nat.pow_le_pow_left (pow_bits_upper p) 2)))
  rw [Nat.mul_pow]
  change (b+2)*4*(h^2*16)*1024 ≤ (b+2)*(65536*h^2)
  rw [show 65536 = (4:Nat)*16*1024 by decide]
  exact Nat.le_of_eq (by ac_rfl)

end MSSC.Wide
