module

public import Sorting.Mean

@[expose] public section

/-!
# Finite smoothing of a target function

Averages of translated targets are taken over auxiliary reference grids.
The grids are used to prove estimates, never to sample comparisons.
-/

namespace Sorting.Tourney
noncomputable section
open Finset

def step (n i : ℕ) : ℝ := (i:ℝ)/n
def rootAt (r n i : ℕ) := rad r (step n i)
def diffuse (n r : ℕ) (F : ℝ → ℝ) (x : ℝ) :=
  mean n (fun i => F (x*rootAt r n i))

structure TestFn (F : ℝ → ℝ) (L : ℝ) : Prop where
  nn : 0 ≤ L
  unit : ∀ x, In01 x → In01 (F x)
  lip : ∀ x y, In01 x → In01 y → |F x - F y| ≤ L * |x - y|

variable {x y L α : ℝ} {F : ℝ → ℝ} {n r i m : ℕ}

theorem step_nn (n i : ℕ) : 0 ≤ step n i := by unfold step;positivity
theorem step_mem (hn : 0 < n) (hi : i ≤ n) : In01 (step n i) :=
  ⟨step_nn _ _,(div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hi)⟩
theorem step_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) : step n i ≤ step n j :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
theorem rootAt_pow (r n i : ℕ) : rootAt r n i ^ size r = step n i :=
  pow_rad r (step_nn _ _)
theorem rootAt_nn (r n i : ℕ) : 0 ≤ rootAt r n i := rad_nn _ (step_nn _ _)
theorem rootAt_mem (r : ℕ) (hn : 0 < n) (hi : i ≤ n) : In01 (rootAt r n i) :=
  ⟨rootAt_nn _ _ _,(rad_mono r (step_nn _ _) (step_mem hn hi).2).trans_eq
    (by simp [rad])⟩
theorem rootAt_mono (r n : ℕ) {i j : ℕ} (h : i ≤ j) : rootAt r n i ≤ rootAt r n j :=
  rad_mono _ (step_nn _ _) (step_mono _ h)

theorem TestFn.diff (h : TestFn F L) (hn : 0 < n) (r : ℕ) :
    TestFn (diffuse n r F) L := by
  refine ⟨h.nn,fun x hx => mean.unit hn (fun i hi => h.unit _ (hx.mul (rootAt_mem r hn hi.le))),
    fun x y hx hy => mean.abs_sub_le hn ?_⟩
  intro i hi
  have ht := rootAt_mem r hn hi.le
  apply (h.lip _ _ (hx.mul ht) (hy.mul ht)).trans
  rw [← sub_mul,abs_mul,abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) ht.2) h.nn

theorem diffuse_comm (m n r s : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    diffuse m r (diffuse n s F) x = diffuse n s (diffuse m r F) x := by
  unfold diffuse
  rw [mean.commute m n (fun i j => F (x*rootAt r m i*rootAt s n j))]
  apply mean.congr
  intro i _
  apply mean.congr
  intro j _
  rw [mul_right_comm]

def pick (α : ℝ) (i : ℕ) := ⌈(i:ℝ)/α⌉₊

theorem pick_bounds (hα : 0 < α) (hα' : α ≤ 1) (i : ℕ) :
    (i:ℝ) ≤ α*pick α i ∧ α*pick α i < (i:ℝ)+1 := by
  have h := (div_le_iff₀ hα).mp (Nat.le_ceil ((i:ℝ)/α))
  have h' := (lt_div_iff₀ hα).mp
    (show (pick α i:ℝ)-1 < (i:ℝ)/α from by
      unfold pick;linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (i:ℝ)/α)])
  unfold pick at *
  constructor <;> linarith only [h,h',hα']

theorem pick_strict (hα : 0 < α) (hα' : α ≤ 1) : StrictMono (pick α) := by
  apply strictMono_nat_of_lt_succ
  intro i
  apply Nat.cast_lt (α := ℝ) |>.mp
  apply (mul_lt_mul_iff_of_pos_left hα).mp
  have h := (pick_bounds hα hα' (i+1)).1
  rw [Nat.cast_add,Nat.cast_one] at h
  exact (pick_bounds hα hα' i).2.trans_le h

theorem pick_lt (hα : 0 < α) (hα' : α ≤ 1) (hm : (m:ℝ) ≤ (n:ℝ)*α)
    (hi : i < m) : pick α i < n := by
  apply (Nat.cast_lt (α := ℝ)).mp
  apply (mul_lt_mul_iff_of_pos_left hα).mp
  have he := (Nat.cast_le (α := ℝ)).mpr hi
  rw [Nat.cast_succ] at he
  rw [mul_comm α (n:ℝ)]
  exact (pick_bounds hα hα' i).2.trans_le (he.trans hm)

theorem pick_position (hα : 0 < α) (hα' : α ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x^size r = y^size r*α) (i n : ℕ) :
    y*rootAt r n i ≤ x*rootAt r n (pick α i) ∧
    x*rootAt r n (pick α i) ≤ y*rootAt r n (i+1) := by
  have hp (i : ℕ) := rootAt_nn r n i
  rw [← pow_le_pow_iff_left₀ (mul_nonneg hy (hp i)) (mul_nonneg hx (hp _)) (size_pos r).ne',
    ← pow_le_pow_iff_left₀ (mul_nonneg hx (hp (pick α i))) (mul_nonneg hy (hp (i+1))) (size_pos r).ne']
  simp only [mul_pow,rootAt_pow,he,step,Nat.cast_add,Nat.cast_one,mul_assoc,← mul_div_assoc]
  obtain ⟨hl,hu⟩ := pick_bounds hα hα' i
  constructor
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (pow_nonneg hy _))
      (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.le (pow_nonneg hy _))
      (Nat.cast_nonneg _)

theorem pick_error (h : TestFn F L) (hα : 0 < α) (hα' : α ≤ 1)
    (hx : In01 x) (hy : In01 y) (he : x^size r = y^size r*α)
    (hn : 0 < n) (hm : (m:ℝ) ≤ (n:ℝ)*α) (hm' : m ≤ n) :
    |(∑ i ∈ range m, F (x*rootAt r n (pick α i))) -
      ∑ i ∈ range m, F (y*rootAt r n i)| ≤ L := by
  let z (i : ℕ) := y*rootAt r n i
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ range m, L*(z (i+1)-z i) := by
      apply sum_le_sum
      intro i hi
      have hv := mem_range.mp hi
      have hh := pick_lt hα hα' hm hv
      have hz := pick_position hα hα' hx.1 hy.1 he i n
      apply (h.lip _ _ (hx.mul (rootAt_mem r hn hh.le))
        (hy.mul (rootAt_mem r hn (hv.le.trans hm')))).trans
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub hz.2 le_rfl) h.nn
    _ ≤ L := by
      rw [← mul_sum,sum_range_sub]
      exact mul_le_of_le_one_right h.nn
        ((sub_le_self _ (mul_nonneg hy.1 (rootAt_nn _ _ _))).trans
          (hy.mul (rootAt_mem r hn hm')).2)

theorem smooth_scaled (h : TestFn F L) (hn : 0 < n) (hx : In01 x) (hy : In01 y)
    (hα : 0 < α) (hα' : α ≤ 1) (he : x^size r = y^size r*α) :
    |diffuse n r F x - diffuse n r F y| ≤ 1-α+(L+1)/n := by
  let m := ⌊(n:ℝ)*α⌋₊
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hm : (m:ℝ) ≤ (n:ℝ)*α := Nat.floor_le (by positivity)
  have hm' := Nat.cast_le.mp (hm.trans (mul_le_of_le_one_right hp.le hα'))
  have hh := mean.transfer (F := fun i => F (x*rootAt r n i))
    (G := fun i => F (y*rootAt r n i)) hn hm'
    (fun i hi => h.unit _ (hx.mul (rootAt_mem r hn hi.le)))
    (fun i hi => h.unit _ (hy.mul (rootAt_mem r hn hi.le)))
    (pick α) (fun _ hi => pick_lt hα hα' hm hi)
    (pick_strict hα hα').injective.injOn (pick_error h hα hα' hx hy he hn hm hm')
  apply hh.trans
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  have h' : (n:ℝ)*α < m+1 := Nat.lt_floor_add_one _
  linarith only [h']

end
end Sorting.Tourney
