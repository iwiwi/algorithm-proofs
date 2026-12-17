module

public import Sorting.Game

@[expose] public section

/-!
# A penalty for cumulative unmet demand
-/

namespace Sorting.Pooling
open Finset

noncomputable section

/-- One coordinate of the dual objective with a quadratic penalty. -/
def offer (t x w : ℝ) := x*w-t*w^2/2

def bid (t x : ℝ) := min 1 (max 0 (x/t))

def penalty (t x : ℝ) := offer t x (bid t x)

variable {t x d u : ℝ}

theorem bid_ok (t x : ℝ) : 0 ≤ bid t x ∧ bid t x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem project (ht : 0 < t) (hu : 0 ≤ u) (hu' : u ≤ 1) (x : ℝ) :
    (x-t*bid t x)*(u-bid t x) ≤ 0 := by
  unfold bid
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hx ht.le),min_eq_right zero_le_one,
      mul_zero,sub_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hx hu
  rw [max_eq_right (div_nonneg hx ht.le)]
  rcases le_total t x with h|h
  · rw [min_eq_left ((one_le_div ht).mpr h),mul_one]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr hu')
  · rw [min_eq_right ((div_le_one ht).mpr h),mul_div_cancel₀ _ ht.ne',sub_self,zero_mul]

theorem optimal_bid (ht : 0 < t) (hu : 0 ≤ u) (hu' : u ≤ 1) (x : ℝ) :
    offer t x u + t*(u-bid t x)^2/2 ≤ penalty t x := by
  unfold penalty offer
  linarith only [project ht hu hu' x]

theorem penalty_step (ht : 0 < t) (x d : ℝ) :
    penalty t (x+d) ≤ penalty t x + bid t x*d+d^2/(2*t) := by
  have he := optimal_bid ht (bid_ok t (x+d)).1 (bid_ok t (x+d)).2 x
  have hsq : 0 ≤ (t*(bid t (x+d)-bid t x)-d)^2/(2*t) := by positivity
  have hm : t*(bid t (x+d)-bid t x)^2/2 -
      d*(bid t (x+d)-bid t x)+d^2/(2*t) ≥ 0 := by
    apply le_trans hsq
    exact le_of_eq (by field_simp;ring)
  unfold penalty offer at he ⊢
  linarith only [he,hm]

theorem penalty_nn (ht : 0 < t) (x : ℝ) : 0 ≤ penalty t x := by
  have h := optimal_bid ht (le_refl 0) zero_le_one x
  rw [offer,mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,sub_zero,zero_add] at h
  exact le_trans (by positivity) h

@[simp] theorem penalty_zero (t : ℝ) : penalty t 0 = 0 := by
  simp [penalty,offer,bid]

theorem missing (ht : 0 < t) (x : ℝ) : max 0 x ≤ penalty t x+t/2 := by
  have h := optimal_bid ht zero_le_one (le_refl 1) x
  rw [offer,mul_one,one_pow,mul_one] at h
  exact max_le (add_nonneg (penalty_nn ht _) (by positivity)) (by
    linarith only [h,mul_nonneg ht.le (sq_nonneg (1-bid t x))])

/- The only input to pricing decisions is the vector of past imbalances. -/
section
variable {A : Type} [Fintype A]

def regret (t : ℝ) (x : A → ℝ) := ∑ i, penalty t (x i)
def loss (x : A → ℝ) := ∑ i, max 0 (x i)
def value (w x : A → ℝ) := ∑ i, w i*x i
def prices (t : ℝ) (x : A → ℝ) := fun i => bid t (x i)

omit [Fintype A] in
theorem prices_ok (t : ℝ) (x : A → ℝ) (i : A) :
    0 ≤ prices t x i ∧ prices t x i ≤ 1 := bid_ok _ _

theorem loss_le (ht : 0 < t) (x : A → ℝ) :
    loss x ≤ regret t x+Fintype.card A*(t/2) := by
  have he := sum_le_sum (s := univ) (fun i _ => missing ht (x i))
  rwa [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at he

theorem regret_step (ht : 0 < t) (x d : A → ℝ) :
    regret t (x+d) ≤ regret t x+value (prices t x) d + (∑ i, d i^2)/(2*t) := by
  have he := sum_le_sum (s := univ) (fun i _ => penalty_step ht (x i) (d i))
  rw [sum_add_distrib,sum_add_distrib] at he
  simp only [div_eq_mul_inv,← sum_mul] at he ⊢
  exact he

end

end
end Sorting.Pooling
