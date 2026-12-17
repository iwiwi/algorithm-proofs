module

public import Sorting.Comparison

@[expose] public section
set_option exponentiation.threshold 5000

/-!
# The finite tournament value theorem

Every approximation here uses deterministic finite sums. The grid size
`n` is only a parameter of the proof and is absent from the decision tree.
-/

namespace Sorting.Tourney
noncomputable section

structure Fine (n r : ℕ) (L : ℝ) : Prop where
  pos : 0 < n
  dvd : bins r ∣ n
  mesh : (L+1)/n ≤ edgeLoss r/2
  tail : (r:ℝ)*((L+1)/n) ≤ 1/10^13
  large : 1000 ≤ n

variable {n r j : ℕ} {a L : ℝ} {F : ℝ → ℝ}

theorem Fine.lower (h : Fine n r L) (hj : 0 < j) (he : j ≤ r) (hp : 0 ≤ L) : Fine n j L := by
  have hm : bits j ≤ bits r := by
    rcases j with _|j <;> rcases r with _|r <;> simp only [bits] <;> omega
  exact ⟨h.pos,(pow_dvd_pow 2 hm).trans h.dvd,
    h.mesh.trans (by linarith only [loss_mono he]),(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by positivity)).trans h.tail,h.large⟩

theorem fine_exists (r m : ℕ) (L : ℝ) : ∃ n, m ≤ n ∧ Fine n r L := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (max (m:ℝ) ((L+1)/(edgeLoss r/2))) (max 1000 ((r:ℝ)*(L+1)*10^13)))
  let n := bins r*k
  have hh : (k:ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_mul_of_pos_left k (bins_pos r))
  obtain ⟨hl,hb⟩ := max_lt_iff.mp (hk.trans_le hh)
  obtain ⟨hb,hs⟩ := max_lt_iff.mp hb
  obtain ⟨hm,ha⟩ := max_lt_iff.mp hl
  have hp := (Nat.cast_nonneg m).trans_lt hm
  have hv : 0 < edgeLoss r/2 := half_pos (loss_pos r)
  refine ⟨n,Nat.cast_le.mp hm.le,Nat.cast_pos.mp hp,Nat.dvd_mul_right _ _,?_,?_,by exact_mod_cast hb.le⟩
  · rw [div_le_iff₀ hp,mul_comm];exact ((div_lt_iff₀ hv).mp ha).le
  · rw [← mul_div_assoc,div_le_div_iff₀ hp (by norm_num)]
    linarith only [hs]

theorem reference_le (hr : 2 ≤ r) (hn : Fine n r L) (hf : TestFn F L) (ht : Flat r F) :
    ideal n r F ≤ value r F 1 + err r := by
  induction r using Nat.strong_induction_on generalizing F with
  | ind r ih =>
    have hp : 0 < r := by omega
    have hu (j : ℕ) (hj : 0 < j) (hj' : j ≤ r) (he : r ≤ 8*j+46) :
        Flat j (diffuse n r F) :=
      flat_next hf hn.pos he (hn.lower hj hj' hf.nn).mesh
    have hh (j : ℕ) (hj : 2 ≤ j) (hj' : j < r) (he : r ≤ 8*j+46) :
        ideal n j (diffuse n r F) ≤ value j (diffuse n r F) 1 + err j :=
      ih j hj' hj (hn.lower (by omega) hj'.le hf.nn) (hf.diff hn.pos r)
        (hu j (by omega) hj'.le he)
    by_cases h : r ≤ 48
    · apply compare_target (M := 0) hf ht hp hn.pos hn.dvd le_rfl hr
      · have hv := start_two hf ht hr hn.pos hn.dvd
          (hn.lower (by decide : 0 < 1) (by omega) hf.nn).dvd
          (hu 1 (by decide) (by omega) (by omega))
        change target n 1 _ ≤ _
        linarith only [hv,err_nn (r-1)]
      · exact fun j hj hj' => hh j hj hj' (by omega)
      · have hv := err_early (show r-1 < 48 by omega)
        rw [Nat.sub_add_cancel hp] at hv
        rwa [zero_div,add_zero]
    obtain ⟨s,rfl⟩ : ∃ s, r = 49+s := ⟨r-49,by omega⟩
    let k := 2+s/2
    apply compare_target (k := k) (M := 1) hf ht hp hn.pos hn.dvd (by unfold k;omega)
      (by unfold k;omega)
    · linarith only [target_ceiling (hf.diff hn.pos (49+s)) hn.pos (k-1),
        aged_nonneg hf k (49+s),err_nn (49+s-1),loss_pos k]
    · exact fun j hj hj' => hh j (by unfold k at hj;omega) hj' (by unfold k at hj;omega)
    · have he := err_late s
      rw [show 48+s+1 = 49+s by omega] at he
      rw [show 49+s-1 = 48+s by omega];exact he

theorem value_floor (hr : 2 ≤ r) (hn : Fine n r L) (hf : TestFn F L) (ht : Flat r F) :
    diffuse n 2 (diffuse n 1 F) 1 / 8 ≤ value r F 1 + 3/10^13 := by
  linarith only [ideal_floor hf hn.pos hr,hn.tail,reference_le hr hn hf ht,err_up r]

/-- Fresh inputs allow a wider range of requests than reflected inputs. -/
def abundance (fresh : Bool) : ℝ := if fresh then 1/4000 else 1/4000000
def credit (fresh : Bool) : ℝ := if fresh then 1/10^5 else 1/10^8

def Plentiful (F : ℝ → ℝ) (fresh : Bool) :=
  ∃ m : ℕ, ∀ n : ℕ, m ≤ n → 0 < n →
    ∀ x : ℝ, 87/100 ≤ x → x ≤ 1 → abundance fresh ≤ diffuse n 1 F x

theorem abundance_pos (fresh) : 0 < abundance fresh := by cases fresh <;> norm_num [abundance]
theorem credit_pos (fresh) : 0 < credit fresh := by cases fresh <;> norm_num [credit]
theorem credit_le (fresh) : credit fresh ≤ 1 := by cases fresh <;> norm_num [credit]

open Finset
variable {fresh : Bool}

theorem high_grid (h : TestFn F L) (hn : 0 < n) (hl : 1000 ≤ n) {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ x : ℝ, 87/100 ≤ x → x ≤ 1 → a ≤ F x) :
    2*a/5 ≤ diffuse n 2 F 1 := by
  let s := Ico ⌈(58/100:ℝ)*n⌉₊ n
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hb : 1000 ≤ (n:ℝ) := by exact_mod_cast hl
  have hm : (n:ℝ)*2/5 ≤ s.card := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ (58/100:ℝ)*n by positivity)
    have hh : ⌈(58/100:ℝ)*n⌉₊ ≤ n := Nat.cast_le (α := ℝ) |>.mp (by linarith only [hb,hc])
    rw [show s.card = n-⌈(58/100:ℝ)*n⌉₊ from Nat.card_Ico _ _,Nat.cast_sub hh]
    linarith only [hb,hc]
  have hs : s ⊆ range n := fun _ hi => mem_range.mpr (mem_Ico.mp hi).2
  have hi (i) (hi : i ∈ s) : a ≤ F (1*rootAt 2 n i) := by
    rw [one_mul]
    apply he _ _ (rootAt_mem _ hn (mem_Ico.mp hi).2.le).2
    apply le_of_pow_le_pow_left₀ (size_pos 2).ne' (rootAt_nn _ _ _)
    rw [rootAt_pow,step,le_div_iff₀ hp,show size 2 = 4 from rfl]
    have hv := (Nat.le_ceil ((58/100:ℝ)*n)).trans (Nat.cast_le.mpr (mem_Ico.mp hi).1)
    linarith only [hp,hv]
  have ht := sum_le_sum hi
  rw [sum_const,nsmul_eq_mul] at ht
  have hu := (mean.mass_bound (F := fun i => F (1*rootAt 2 n i)) hn s hs
    (fun i hi => h.unit _ (InOne.mul (rootAt_mem 2 hn hi.le)))).1
  unfold diffuse
  apply (mul_le_mul_iff_of_pos_left hp).mp
  linarith only [hu,ht,mul_le_mul_of_nonneg_right hm ha]

theorem nominal (hr : 0 < r) (hf : TestFn F L) (hl : L ≤ (size (8*r):ℝ))
    (hc : Plentiful F fresh) : credit fresh ≤ value r F 1 := by
  obtain ⟨m,hm⟩ := hc
  obtain ⟨n,hn,h⟩ := fine_exists r m L
  have hh := hm n hn h.pos
  have h₁ : (size (8*r):ℝ) ≤ size (8*r+46) :=
    Nat.cast_le.mpr (size_mono (by omega))
  have ht := flat_top hf ((div_le_div_of_nonneg_right (hl.trans h₁) (margin_rpos r).le).trans
    ((smooth_budget r).trans (half_le_self (loss_pos _).le)))
  have hc' : credit fresh ≤ abundance fresh/20 - 3/10^13 := by
    cases fresh <;> norm_num [credit,abundance]
  by_cases he : r = 1
  · subst r
    have he : edgeLoss 1 ≤ 3/10^13 := by rw [loss_eq];norm_num
    linarith only [hc',base_lower hf ht h.pos h.dvd,hh 1 (by norm_num) le_rfl,he,
      abundance_pos fresh]
  linarith only [hc',value_floor (by omega : 2 ≤ r) h hf ht,
    high_grid (hf.diff h.pos 1) h.pos h.large (abundance_pos _).le hh]

end
end Sorting.Tourney
