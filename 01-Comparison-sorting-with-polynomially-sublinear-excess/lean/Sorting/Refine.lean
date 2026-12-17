module

public import Sorting.Diffuse

@[expose] public section

/-!
# Changing the auxiliary grid

The error of refining any root grid is at most L/n for a function
with Lipschitz constant L. We also compare a prefix of the grid to
a full average on a shorter interval.
-/

namespace Sorting.Tourney
noncomputable section
open Finset

variable {r n m i j k : ℕ} {F : ℝ → ℝ} {L x : ℝ}

theorem root_refine (r : ℕ) (_hn : 0 < n) (hm : 0 < m) (hk : k < m) :
    rootAt r n i ≤ rootAt r (n*m) (i*m+k) ∧
    rootAt r (n*m) (i*m+k) ≤ rootAt r n (i+1) := by
  have hh (j : ℕ) : rootAt r (n*m) (j*m) = rootAt r n j := by
    unfold rootAt step
    push_cast
    field_simp
  constructor
  · rw [← hh i]
    exact rootAt_mono _ _ (Nat.le_add_right _ _)
  · rw [← hh (i+1)]
    apply rootAt_mono
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left hk.le _

theorem refine_diffuse (h : TestFn F L) (hx : In01 x) (hn : 0 < n) (hm : 0 < m)
    (r : ℕ) :
    |diffuse (n*m) r F x - diffuse n r F x| ≤ L/n := by
  unfold diffuse
  rw [mean.subdivide,← mean.sub,mean,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ i ∈ range n, L * (rootAt r n (i+1) - rootAt r n i))
  · apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    let G k := F (x * rootAt r (n*m) (i*m+k))
    change |mean m G - F (x*rootAt r n i)| ≤ _
    conv_lhs => rhs; rhs; rw [← mean.const hm (F _)]
    apply mean.abs_sub_le hm
    intro k hk
    obtain ⟨h₁,h₂⟩ := root_refine (i := i) r hn hm hk
    have ht : In01 (rootAt r (n*m) (i*m+k)) :=
      ⟨rootAt_nn _ _ _,h₂.trans (rootAt_mem r hn hi').2⟩
    apply (h.lip _ _ (hx.mul ht) (hx.mul (rootAt_mem r hn hi'.le))).trans
    rw [← mul_sub,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg (sub_nonneg.mpr h₁)]
    apply mul_le_mul_of_nonneg_left _ h.nn
    exact (mul_le_of_le_one_left (sub_nonneg.mpr h₁) hx.2).trans (by linarith only [h₂])
  · rw [← mul_sum,sum_range_sub]
    exact mul_le_of_le_one_right h.nn
      ((sub_le_self _ (rootAt_nn _ _ _)).trans (rootAt_mem r hn le_rfl).2)

theorem grid_le (h : TestFn F L) (hx : In01 x) (hn : 0 < n) (hi : 0 < i)
    (he : i ≤ n) (r : ℕ) :
    diffuse i r F x ≤ diffuse n r F x + 2*L/i := by
  have hei := (abs_le.mp (refine_diffuse h hx hi hn r)).1
  rw [Nat.mul_comm i n] at hei
  have hen := (abs_le.mp (refine_diffuse h hx hn hi r)).2
  have ht := div_le_div_of_nonneg_left h.nn (Nat.cast_pos.mpr hi) (Nat.cast_le.mpr he)
  rw [mul_div_assoc]
  linarith only [hei,hen,ht]

theorem root_product (r n : ℕ) (hi : 0 < i) (j : ℕ) :
    rootAt r n i * rootAt r i j = rootAt r n j := by
  rw [← rad_pow r (mul_nonneg (rootAt_nn r n i) (rootAt_nn r i j)),mul_pow,
    rootAt_pow,rootAt_pow]
  unfold rootAt step
  field_simp

theorem prefix_le (h : TestFn F L) (hn : 0 < n) (he : i ≤ n) (r : ℕ) :
    ∑ j ∈ range i, F (rootAt r n j) ≤
      (i:ℝ) * diffuse n r F (rootAt r n i) + 2*L := by
  rcases i with _|i
  · simp only [Nat.cast_zero,zero_mul,zero_add,range_zero,sum_empty]
    exact mul_nonneg (by norm_num) h.nn
  have hi : 0 < i+1 := Nat.succ_pos _
  have hp : 0 < (↑(i+1:ℕ):ℝ) := Nat.cast_pos.mpr hi
  have hh := mul_le_mul_of_nonneg_left (grid_le h (rootAt_mem r hn he) hn hi he r) hp.le
  rw [mul_add,mul_div_cancel₀ _ hp.ne'] at hh
  apply le_trans _ hh
  rw [diffuse,mean,mul_div_cancel₀ _ hp.ne']
  simp only [root_product r n hi,le_refl]

end
end Sorting.Tourney
