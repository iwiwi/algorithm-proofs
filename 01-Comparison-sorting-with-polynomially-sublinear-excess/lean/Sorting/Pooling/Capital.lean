module

public import Sorting.Pooling.Tray

@[expose] public section

/-!
# Continuing from small prices to binary insertion
-/

namespace Sorting.Pooling
open Finset

noncomputable section

variable {b x y t θ Z L D : ℝ}

/-- The tangent to the exponential graph, taken in log coordinates.
This permits a local construction valid only for sufficiently small prices. -/
def tangent (b x : ℝ) : ℝ := if x ≤ b then x else b*(1+Real.log (x/b))

theorem tan_le (hb : 0 < b) (hx : 0 < x) : tangent b x ≤ x := by
  unfold tangent
  split
  · exact le_rfl
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hb)) hb.le
    rw [mul_sub,mul_div_cancel₀ _ hb.ne'] at h
    linarith only [h]

theorem tan_min (hb : 0 < b) (x : ℝ) : min x b ≤ tangent b x := by
  unfold tangent
  split
  · exact min_le_left _ _
  next h =>
    exact (min_le_right _ _).trans (le_mul_of_one_le_right hb.le
      (le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hb).mpr (le_of_not_ge h)))))

theorem tan_mono (hb : 0 < b) (h : x ≤ y) : tangent b x ≤ tangent b y := by
  unfold tangent
  split
  next h' => exact (le_min h h').trans (tan_min hb y)
  next h' =>
    have h₁ := lt_of_not_ge h'
    rw [ite_eq_right (h₁.trans_le h).not_ge]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Real.log_le_log (div_pos (hb.trans h₁) hb) (div_le_div_of_nonneg_right h hb.le))) hb.le

theorem tan_step (hb : 0 < b) (hx : 0 < x) (ht : 1 ≤ t) :
    tangent b (x*t) ≤ min x b*t + (tangent b x - min x b) := by
  rcases le_or_gt x b with he|he
  · rw [min_eq_left he,show tangent b x = x from ite_eq_left he,sub_self,add_zero]
    exact tan_le hb (mul_pos hx (zero_lt_one.trans_le ht))
  · have hh := he.trans_le (le_mul_of_one_le_right hx.le ht)
    have hp := zero_lt_one.trans_le ht
    rw [min_eq_right he.le,tangent,tangent,ite_eq_right hh.not_ge,ite_eq_right he.not_ge,
      mul_div_right_comm,Real.log_mul (div_pos hx hb).ne' hp.ne']
    linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hb.le]

theorem tan_finish (hb : 0 < b) (h : Real.exp (1/b) ≤ x) : 1 ≤ tangent b x := by
  by_cases hb1 : 1 ≤ b
  · exact (le_min ((Real.one_le_exp (by positivity)).trans h) hb1).trans (tan_min hb x)
  · have hp := (Real.exp_pos _).trans_le h
    have he : Real.exp (1/b) ≤ x/b :=
      h.trans (le_div_self hp.le hb (le_of_not_ge hb1))
    have hh := (Real.log_le_log (Real.exp_pos _) he)
    rw [Real.log_exp] at hh
    have hx := lt_of_not_ge hb1 |>.trans_le ((Real.one_le_exp (by positivity)).trans h)
    rw [tangent,ite_eq_right hx.not_ge]
    linarith only [hb,(div_le_iff₀ hb).mp hh]

end
end Sorting.Pooling
