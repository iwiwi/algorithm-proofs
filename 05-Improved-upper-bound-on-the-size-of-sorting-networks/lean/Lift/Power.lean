module

public import Lift.SubtreeBudget

/-! # A lower bound for a fixed power by rounded squaring -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit


/-!
The path charge assigned to an edge will be c bits divided by P.
We check 2^c ≤ r^P without constructing the numerator of that huge power.
All roundings of the mantissa are downwards.
-/

theorem power_product (a b : Rat) (k : Nat) : (a*b)^k = a^k*b^k := by
  induction k with
  | zero => simp [Rat.pow_zero,Rat.mul_one]
  | succ k ih => rw [Rat.pow_succ,ih,Rat.pow_succ,Rat.pow_succ b]; grind

theorem power_sum (a : Rat) (k l : Nat) : a^(k+l) = a^k*a^l := by
  induction l with
  | zero => simp [Rat.pow_zero,Rat.mul_one]
  | succ l ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ a l,Rat.mul_assoc]

theorem power_reflect {x y : Rat} (hx : 0 < x) (hy : 0 ≤ y)
    {k : Nat} (hk : 0 < k) (h : x^k ≤ y^k) : x ≤ y := by
  cases k with
  | zero => contradiction
  | succ k =>
    apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (n:=k) hx)
    rw [Rat.pow_succ,Rat.pow_succ] at h
    rcases (show y ≤ x ∨ x ≤ y from Rat.le_total) with he|he
    · exact Rat.le_trans h (rat_mul_le_mul_of_nonneg_right (rat_pow_le_pow hy he k) hy)
    · exact Rat.mul_le_mul_of_nonneg_left he (Rat.pow_nonneg (Rat.le_of_lt hx))

theorem nn (a : Nat) : (0:Rat) ≤ a := Rat.natCast_le_natCast.mpr (Nat.zero_le _)

namespace Squaring

structure State where
  exponent : Nat
  mantissa : Nat

def step (H : Nat) (s : State) : State :=
  let b := if 2*H*H ≤ s.mantissa*s.mantissa then 1 else 0
  ⟨s.exponent+s.exponent+b,s.mantissa*s.mantissa/(2^b*H)⟩

def value (s : State) := 2^s.exponent*s.mantissa

theorem step_le (H : Nat) (s : State) :
    value (step H s)*H ≤ value s*value s := by
  let b := if 2*H*H ≤ s.mantissa*s.mantissa then 1 else 0
  change (2^(s.exponent+s.exponent+b)*(s.mantissa*s.mantissa/(2^b*H)))*H ≤ _
  rw [Nat.pow_add,Nat.pow_add,value]
  have := Nat.mul_le_mul_left (2^s.exponent*2^s.exponent)
    (Nat.div_mul_le_self (s.mantissa*s.mantissa) (2^b*H))
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using this

def simulate (H m : Nat) : Nat → State
  | 0 => ⟨0,m⟩
  | k+1 => step H (simulate H m k)

theorem approx {x : Rat} (H m : Nat) (hH : 0<H) (hm : (m:Rat) ≤ x*H) (k : Nat) :
    (value (simulate H m k) : Rat) ≤ x^(2^k)*H := by
  induction k with
  | zero =>
    simpa only [simulate,value,Nat.pow_zero,Nat.one_mul,Rat.pow_one] using hm
  | succ k ih =>
    have h := Rat.natCast_le_natCast.mpr (step_le H (simulate H m k))
    simp only [Rat.natCast_mul] at h
    have h₁ := rat_mul_le_mul_of_nonneg_right ih (nn (value (simulate H m k)))
    have h₂ := Rat.mul_le_mul_of_nonneg_left ih (Rat.le_trans (nn _) ih)
    have h₃ := Rat.le_trans (Rat.le_trans h h₁) h₂
    rw [simulate,Nat.pow_succ,Nat.mul_two,power_sum]
    apply Rat.le_of_mul_le_mul_left _ (rat_natCast_pos hH)
    grind

theorem check {x : Rat} {H m k c : Nat} (hH : 0<H) (hm : (m:Rat) ≤ x*H)
    (hc : c ≤ (simulate H m k).exponent) (hf : H ≤ (simulate H m k).mantissa) :
    (2:Rat)^c ≤ x^(2^k) := by
  have h₁ : 2^c*H ≤ value (simulate H m k) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hc) hf
  have h₂ := Rat.natCast_le_natCast.mpr h₁
  rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at h₂
  exact Rat.le_of_mul_le_mul_right (Rat.le_trans h₂ (approx H m hH hm k)) (rat_natCast_pos hH)

end Squaring
end VariableTree
