module

public import Convolution.Chunks.Levels

@[expose] public section
set_option autoImplicit false

/-! Uniform choice of the arity of the three nested loops. -/

namespace MSSC.Chunks
open Wide

def arity (b : Nat) := 2^(bits (b+1)/3 + 1)
def factor (b : Nat) := (b+1) * arity b
def charge (x : Input) := factor x.b * peakRate x.n

theorem arity_pos (b : Nat) : 0 < arity b := Nat.pow_pos (by decide)

theorem below (b : Nat) : b+1 ≤ arity b ^ 3 := by
  rw [arity,← Nat.pow_mul]
  exact Nat.le_trans (bits_pow_bound _) (Nat.pow_le_pow_right (by decide) (by omega))

theorem above (b : Nat) : arity b ^ 3 ≤ (b+1)*32 := by
  rw [arity,← Nat.pow_mul]
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide) (show _ ≤ bits (b+1)+3 by omega))
  rw [Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (pow_bits_upper (Nat.succ_pos _)))
    (by rw [Nat.mul_assoc]; exact Nat.le_refl _)

theorem power_cost (b : Nat) : arity b ^ 4 ≤ factor b * 32 := by
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (above b)) (Nat.le_of_eq (by unfold factor; ac_rfl))

theorem factor_pos (b : Nat) : 0 < factor b := Nat.mul_pos (Nat.succ_pos _) (arity_pos _)

theorem linear_cost (b : Nat) : b+1 ≤ factor b := Nat.le_mul_of_pos_right _ (arity_pos _)

theorem one (x : Input) : peakRate x.n ≤ charge x :=
  Nat.le_mul_of_pos_left _ (factor_pos _)

def low (n b : Nat) := decide (16 < n) && decide (b < 2^(n/3))

theorem shelf_low {n b : Nat} (h : low n b = true) :
    2^n * (b+1) ≤ peakRate n := by
  have hb := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  let j := n/3
  have hx : b+1 ≤ 2^j := hb
  apply Nat.le_trans (Nat.mul_le_mul_left _ hx)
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

theorem small_low {n b : Nat} (h : low n b = true) : b+1 ≤ 2^n :=
  Nat.le_trans (show b+1 ≤ 2^(n/3) from of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)
    (Nat.pow_le_pow_right (by decide) (by omega))

abbrev Low := {x : Input // low x.n x.b = true}
abbrev High := {x : Input // low x.n x.b = false}

def source : Base (fun z : Low => z.val.n) (fun z => z.val.data) Subtype.val := by
  have e (z : Low) := small_low z.property
  have d : Poly (dim (I:=Low) Subtype.val) (dim Subtype.val) := Poly.base _
  refine ⟨⟨d,(Small.pow2 d).le e,fun _ => Nat.succ_pos _,.by_le fun z => shelf_low z.property,
    .by_le fun z => ?_⟩,Fast.id _⟩
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (e z)) (shelf_low z.property)

end MSSC.Chunks
