module

public import Convolution.Bounds

@[expose] public section
set_option autoImplicit false

/-! A scatter uses right-to-left insertion. Every intermediate integer
is the sum at one key over a suffix of the original list. -/

namespace MSSC
variable {A : Type}

theorem maxInput_mem {p : A × Int} {l : List (A × Int)} (h : p ∈ l) :
    bits p.2.natAbs ≤ maxInput l := by
  induction l with
  | nil => cases h
  | cons q l ih =>
    rcases List.mem_cons.mp h with h|h
    · subst p; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem accumulator_bits [DecidableEq A] (k : A) (l s : List (A × Int))
    (h : ∀ p ∈ s, p ∈ l) (hl : s.length ≤ l.length) :
    bits (scatter s k).natAbs ≤ maxInput l + bits l.length := by
  have he : (scatter s k).natAbs ≤ s.length * 2^maxInput l := by
    rw [scatter_apply]
    apply Nat.le_trans (total_abs _ _)
    apply mass_bound
    intro p hp
    split
    · exact Nat.le_trans (bits_pow_bound _)
        (Nat.pow_le_pow_right (by decide) (maxInput_mem (h _ hp)))
    · exact Nat.zero_le _
  have hu := Nat.lt_of_le_of_lt he (Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_le_of_lt hl Nat.lt_log2_self) (Nat.pow_pos (by decide : 0 < 2)))
  rw [← Nat.pow_add] at hu
  by_cases hz : (scatter s k).natAbs = 0
  · simp [bits,hz]; omega
  have := (Nat.log2_lt hz).mpr hu
  unfold bits
  omega

end MSSC
