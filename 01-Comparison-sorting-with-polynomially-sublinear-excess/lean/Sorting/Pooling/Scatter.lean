module

public import Sorting.Pooling.Flow
public import Sorting.Mean

@[expose] public section

/-!
# Finite transfers with a specified output for each possible bin
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open scoped Classical
variable {I U A D : Type} {s : Finset I} {m : I → ℝ} {p : I → D} {b : ℝ}

def scatter (s : Finset I) (p : I → D) (m : I → ℝ) (d : D) :=
  ∑ i ∈ s, if p i = d then m i else 0

theorem scatter_nn (p : I → D) (hm : ∀ i ∈ s, 0 ≤ m i) (d : D) :
    0 ≤ scatter s p m d := by
  apply sum_nonneg
  intro i hi
  split
  · exact hm i hi
  · exact le_rfl

theorem scatter_lower (hm : ∀ i ∈ s, 0 ≤ m i) {i : I} {d : D} (hi : i ∈ s) (he : p i = d) :
    m i ≤ scatter s p m d := by
  unfold scatter
  have hp (j) (hj : j ∈ s) : 0 ≤ if p j = d then m j else 0 := by
    split
    next => exact hm _ hj
    next => exact le_rfl
  simpa only [ite_eq_left he] using single_le_sum hp hi

theorem scatter_pos {d : D} (hp : 0 < scatter s p m d) :
    ∃ i ∈ s, p i = d ∧ 0 < m i := by
  by_contra! hn
  apply hp.not_ge
  apply sum_nonpos
  intro i hi
  split
  next h => exact hn i hi h
  next => exact le_rfl

variable [Fintype D]

theorem scatter_value (w : D → ℝ) (s : Finset I) (p : I → D) (m : I → ℝ) :
    value w (scatter s p m) = ∑ i ∈ s, m i*w (p i) := by
  unfold value scatter
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [mul_ite,mul_comm]

theorem scatter_cap (p : I → D) (hm : ∀ i ∈ s, 0 ≤ m i) (he : ∑ i ∈ s, m i ≤ b) :
    Capped (scatter s p m) b := by
  refine ⟨scatter_nn p hm,?_⟩
  have hh := scatter_value (fun _ => 1) s p m
  simp only [value,one_mul,mul_one] at hh
  exact hh.le.trans he

theorem scatter_id (m : I → ℝ) (s : Finset I) {i : I} (hi : i ∈ s) :
    scatter s id m i = m i := by simp [scatter,hi]

variable [Fintype A] {k : A → D → ℝ} {x : A → ℝ}

theorem move_nn (hk : Kernel k) (hx : ∀ i, 0 ≤ x i) (d : D) : 0 ≤ move x k d :=
  sum_nonneg fun i _ => mul_nonneg (hx i) ((hk i).1 d)

theorem Kernel.transfer (hk : Kernel k) (hx : Capped x b) {y : D → ℝ}
    (hy : y ≤ move x k) (hn : ∀ d, 0 ≤ y d) : Capped y b :=
  ⟨hn,(sum_le_sum (fun d _ => hy d)).trans (hk.mass hx).2⟩

theorem Kernel.lower (hk : Kernel k) (hx : ∀ i, 0 ≤ x i) (d : D)
    (f : I → A) (hi : Set.InjOn f ↑s) (hm : ∀ i ∈ s, m i ≤ x (f i) * k (f i) d) :
    ∑ i ∈ s, m i ≤ move x k d := by
  exact sum_le_sum_of_injOn f hi (subset_univ _) hm
    (fun i _ _ => mul_nonneg (hx i) ((hk i).1 d))

theorem Capped.weaken {b' : ℝ} (h : Capped x b) (hh : b ≤ b') : Capped x b' :=
  ⟨h.1,h.2.trans hh⟩

theorem Capped.trim (h : Capped x b) {y : A → ℝ} (hn : ∀ i, 0 ≤ y i) (he : y ≤ x) :
    Capped y b := ⟨hn,(sum_le_sum (fun i _ => he i)).trans h.2⟩

theorem Capped.pay (h : Capped x b) {w : A → ℝ} (hw : ∀ i, In01 (w i)) :
    0 ≤ value w x ∧ value w x ≤ b :=
  ⟨sum_nonneg fun i _ => mul_nonneg (hw i).1 (h.1 i),
    (sum_le_sum (fun i _ => mul_le_of_le_one_left (h.1 i) (hw i).2)).trans h.2⟩

end
end Sorting.Pooling
