module

public import Sorting.Pooling.Plan

@[expose] public section

/-!
# Choosing the reserve and the initial price
-/

namespace Sorting.Pooling
open Finset

noncomputable section

namespace Policy
variable (q : Policy)

def raw : ℝ := 1/(q.t:ℝ)^((q.k:ℝ)*q.θ)
def initial : ℝ := min q.raw q.b
def cut (w : ℝ) := q.X*w*q.H
def Z (w : ℝ) := q.t*q.cut w

theorem rate : 1/(q.t:ℝ) ≤ q.c.rate := by
  have hr : ⌈1/q.c.rate⌉₊ ≤ q.t :=
    (le_max_of_le_right (le_max_left _ _) : ⌈1/q.c.rate⌉₊ ≤ q.c.start).trans q.start
  exact (one_div_le q.pos q.c.rate_pos).mpr (Nat.ceil_le.mp hr)

theorem gain : 1/(q.t:ℝ) ≤ q.c.gain := by
  have hg : ⌈1/q.c.gain⌉₊ ≤ q.t :=
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)) :
      ⌈1/q.c.gain⌉₊ ≤ q.c.start).trans q.start
  exact (one_div_le q.pos q.c.gain_pos).mpr (Nat.ceil_le.mp hg)

theorem minLength : q.c.minLength ≤ q.t :=
  Nat.ceil_le.mp ((le_max_of_le_right (le_max_of_le_right (le_max_right _ _)) :
      ⌈q.c.minLength⌉₊ ≤ q.c.start).trans q.start)

theorem price : 1/(q.t:ℝ) ≤ q.initial := by
  apply le_min _ q.bt
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos q.pos _) (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le q.t1 q.θk)

theorem least : 1/(q.t:ℝ)^2 ≤ q.c.rate*q.initial := by
  rw [sq,← one_mul (1:ℝ),← div_mul_div_comm]
  exact mul_le_mul q.rate q.price (one_div_pos.mpr q.pos).le q.c.rate_pos.le

theorem budget : 1/(q.c.rate*q.initial)^q.c.p ≤ (q.H:ℝ) := by
  have hp := q.pos
  calc
    _ ≤ 1/(1/(q.t:ℝ)^2)^q.c.p :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) q.least _)
    _ = (q.H:ℝ) := by simp [one_div,inv_pow,H,pow_mul]

theorem decrease : 2*(5/q.X) ≤ q.c.gain*(q.c.rate*q.initial) := by
  have hp := q.pos
  apply le_trans _ (mul_le_mul q.gain q.least (by positivity) q.c.gain_pos.le)
  unfold X
  field_simp
  linarith only [q.t10]

theorem margin : 1/q.X ≤ q.c.rate*q.initial := by
  apply le_trans _ q.least
  exact one_div_le_one_div_of_le (pow_pos q.pos _) (pow_le_pow_right₀ q.t1 (by decide : 2 ≤ 4))

variable {w : ℝ}

theorem cp (hw : 0 < w) : 0 < q.cut w :=
  mul_pos (mul_pos q.Xp hw) (zero_lt_one.trans_le q.H1)
theorem zp (hw : 0 < w) : 0 < q.Z w := mul_pos q.pos (q.cp hw)
theorem full (w : ℝ) : q.G*w = (q.t:ℝ)^q.k*q.Z w := by
  rw [q.scale,Z,cut]
  ring
theorem cn (hw : 0 < w) : q.cut w < q.G*w := by
  rw [q.full]
  have h := lt_mul_of_one_lt_left (q.cp hw) (show 1 < (q.t:ℝ) by linarith only [q.t10])
  exact h.trans_le (le_mul_of_one_le_left (q.zp hw).le (one_le_pow₀ q.t1))
theorem finish' (hw : 0 < w) : 1 ≤ tangent q.b ((q.Z w/q.cut w)^q.θ) := by
  rw [Z,mul_div_cancel_right₀ _ (q.cp hw).ne']
  exact q.finish
theorem raw_eq (hw : 0 < w) : (q.Z w/((q.G:ℝ)*w))^q.θ = q.raw := by
  have hp := q.pos
  have hz := q.zp hw
  rw [raw, q.full, show q.Z w / ((q.t:ℝ)^q.k*q.Z w) = 1/(q.t:ℝ)^q.k by field_simp,
    Real.div_rpow zero_le_one (pow_nonneg hp.le _),Real.one_rpow,Real.rpow_natCast_mul hp.le]

end Policy

end
end Sorting.Pooling
