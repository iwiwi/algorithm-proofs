module

public import Sorting.Pooling.Price

@[expose] public section

/-!
# A worst-path inequality for any stream of adaptive deliveries
-/

namespace Sorting.Pooling
open Finset

noncomputable section

variable {A : Type} [Fintype A] {q y x : A → ℝ} {m t v a c e : ℝ}

def Capped (q : A → ℝ) (m : ℝ) : Prop := (∀ i, 0 ≤ q i) ∧ ∑ i, q i ≤ m

theorem Capped.le (hq : Capped q m) (i) : q i ≤ m :=
  (single_le_sum (s := univ) (fun j _ => hq.1 j) (mem_univ i)).trans hq.2

theorem Capped.nn (hq : Capped q m) : 0 ≤ m :=
  (sum_nonneg fun i _ => hq.1 i).trans hq.2

theorem Capped.sq (hq : Capped q m) (hy : Capped y m) (hm : m ≤ v) :
    ∑ i, ((q-y) i)^2 ≤ 2*v*m := by
  have hv := hq.nn.trans hm
  calc
    _ ≤ ∑ i, v*(q i+y i) := by
      apply sum_le_sum
      intro i _
      rw [Pi.sub_apply]
      linarith only [mul_le_mul_of_nonneg_right ((hq.le i).trans hm) (hq.1 i),
        mul_le_mul_of_nonneg_right ((hy.le i).trans hm) (hy.1 i),mul_nonneg (hq.1 i) (hy.1 i)]
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      linarith only [mul_le_mul_of_nonneg_left hq.2 hv,mul_le_mul_of_nonneg_left hy.2 hv]

@[simp] theorem regret_zero (t : ℝ) : regret (A := A) t 0 = 0 := by simp [regret]
@[simp] theorem value_zero (w : A → ℝ) : value w 0 = 0 := by simp [value]

theorem value_sub (w q y : A → ℝ) : value w (q-y) = value w q - value w y := by
  simp only [value,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem value_add (w q y : A → ℝ) : value w (q+y) = value w q + value w y := by
  simp only [value,Pi.add_apply,mul_add,sum_add_distrib]

theorem loss_add (x y : A → ℝ) : loss (x+y) ≤ loss x+loss y := by
  unfold loss
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem loss_mono (h : x ≤ y) : loss x ≤ loss y :=
  sum_le_sum fun i _ => max_le_max le_rfl (h i)

theorem loss_nonneg (x : A → ℝ) : 0 ≤ loss x :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem loss_of_le (h : q ≤ y) : loss (y-q) = ∑ i, (y i-q i) := by
  exact sum_congr rfl (fun i _ => max_eq_right (sub_nonneg.mpr (h i)))

/-- A rule for a single group. The actual target and outcome may both
be selected after seeing the prices, even on an adaptive path. -/
theorem price_step (ht : 0 < t) (ha : 0 ≤ a)
    (hq : Capped q m) (hy : Capped y m) (hm : m ≤ v)
    (hc : c ≤ e + a*(value (prices t x) y-value (prices t x) q)) :
    c + a*regret t (x+(q-y)) ≤ e + a*regret t x + (a*v/t)*m := by
  have hr := regret_step ht x (q-y)
  rw [value_sub] at hr
  have hu := div_le_div_of_nonneg_right (hq.sq hy hm) (by positivity : (0:ℝ) ≤ 2*t)
  have he : (a*v/t)*m = a*((2*v*m)/(2*t)) := by field_simp
  linarith only [hc,he,mul_le_mul_of_nonneg_left hr ha,mul_le_mul_of_nonneg_left hu ha]

/-- A single accounting rule including the terminal penalty and an
arbitrary target that is allowed to exceed the served requests. -/
theorem price_finish {r : A → ℝ} {f : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hc : c + a*regret t (q-y) ≤ e) (hf : loss (r-q) ≤ f) :
    c + a*loss (r-y) ≤ e + a*(f+Fintype.card A*(t/2)) := by
  have h := loss_add (r-q) (q-y)
  rw [sub_add_sub_cancel] at h
  have he := h.trans (add_le_add hf (loss_le ht (q-y)))
  linarith only [hc,mul_le_mul_of_nonneg_left he ha]

end
end Sorting.Pooling
