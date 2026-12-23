module

public import Convolution.Digits.Big

@[expose] public section
set_option autoImplicit false

/-! The long branch needs no extra arity factor. In the short branch
the number J of levels is a positive parameter of the construction. -/

namespace MSSC.Heavy

def arity (j b : Nat) := 2^(bits (b+1)/(j+1)+1)
def multiplier (j n b : Nat) := if b < 2^(n/3) then arity j b else 1
def weight (j n b : Nat) := (b+1)*multiplier j n b
def scale (x : Input) := x.n+bits (x.b+1)
def allowance (j : Nat) (x : Input) := weight j x.n x.b * peakRate x.n
def extra (j : Nat) := 4*2^(j+1)

theorem arity_pos (j b : Nat) : 0 < arity j b := Nat.pow_pos (by decide)

theorem arity_min (j b : Nat) : b+1 ≤ arity j b^(j+1) := by
  rw [arity,← Nat.pow_mul]
  exact Nat.le_trans (bits_pow_bound _) (Nat.pow_le_pow_right (by decide)
    (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self _))))

theorem arity_max (j b : Nat) : arity j b^(j+1) ≤ (b+1)*extra j := by
  rw [arity,← Nat.pow_mul,Nat.add_mul,Nat.one_mul,Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)))
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Wide.pow_bits_upper (Nat.succ_pos _)))
    (Nat.le_of_eq (Nat.mul_assoc ..))

theorem multiplier_pos (j n b : Nat) : 0 < multiplier j n b := by
  unfold multiplier; split
  · exact arity_pos ..
  · decide

theorem multiplier_spec (j n b : Nat) :
    0 < multiplier j n b ∧ multiplier j n b ^ (j+1) ≤ (b+1)*(4*2^(j+1)) ∧
    (2^(n/3) ≤ b → multiplier j n b = 1) := by
  refine ⟨multiplier_pos ..,?_,fun h => ite_eq_right (Nat.not_lt.mpr h)⟩
  have e : multiplier j n b ≤ arity j b := by
    unfold multiplier; split
    · exact Nat.le_refl _
    · exact arity_pos ..
  exact Nat.le_trans (Nat.pow_le_pow_left e _) (arity_max ..)

theorem one (j n b : Nat) : b+1 ≤ weight j n b :=
  Nat.le_mul_of_pos_right _ (multiplier_pos ..)

theorem weight_pos (j n b : Nat) : 0 < weight j n b :=
  Nat.lt_of_lt_of_le (Nat.succ_pos _) (one ..)

theorem all_scans (j : Nat) (x : Input) : 2^x.n * (x.b+1) ≤ allowance j x := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (one ..) (cube_peak _)

variable {I : Type} {p : I → Input}

theorem dimension : Poly (fun i => scale (p i)) (Chunks.dim p) :=
  (Poly.base _).mono fun _ => Nat.le_add_right ..

theorem precision : Small (fun i => scale (p i)) (Chunks.width p) :=
  (Poly.base _).mono fun _ => Nat.le_add_left ..

end MSSC.Heavy
