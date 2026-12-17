module

public import Sorting.Pooling.CComparison

@[expose] public section

/-!
# Lower approximation at full mass on the bottom rank
-/

namespace Sorting.Crown
open Tourney
open Finset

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

theorem reference_le (hr : 1 ≤ r) (hn : Fine n r L) (hf : TestFn F L) (ht : Flat r F) :
    ideal n r F ≤ value r F 1 + err r := by
  induction r using Nat.strong_induction_on generalizing F with
  | ind r ih =>
    have hp : 0 < r := by omega
    have hu (j : ℕ) (hj : 0 < j) (hj' : j ≤ r) (he : r ≤ 2*j+20) :
        Flat j (diffuse n r F) :=
      flat_next hf hn.pos he (hn.lower hj hj' hf.nn).mesh
    have hh (j : ℕ) (hj : 1 ≤ j) (hj' : j < r) (he : r ≤ 2*j+20) :
        ideal n j (diffuse n r F) ≤ value j (diffuse n r F) 1 + err j :=
      ih j hj' hj (hn.lower (by omega) hj'.le hf.nn) (hf.diff hn.pos r)
        (hu j (by omega) hj'.le he)
    by_cases h : r ≤ 22
    · apply compare_target (M := 0) hf ht hp hn.pos hn.dvd le_rfl hr
      · change diffuse n r F 1 / 4 ≤ _
        have hh' : edgeLoss r ≤ edgeLoss 1 := loss_mono hr
        linarith only [base_lower hf ht hp hn.pos hn.dvd,hh',loss_pos 1,err_nn (r-1)]
      · exact fun j hj hj' => hh j hj hj' (by omega)
      · have hv := err_early (show r-1 < 22 by omega)
        rw [Nat.sub_add_cancel hp] at hv
        rwa [zero_div,add_zero]
    obtain ⟨s,rfl⟩ : ∃ s, r = 23+s := ⟨r-23,by omega⟩
    let k := 2+s/2
    apply compare_target (k := k) (M := 1) hf ht hp hn.pos hn.dvd (by unfold k;omega)
      (by unfold k;omega)
    · linarith only [target_ceiling (hf.diff hn.pos (23+s)) hn.pos (k-1),
        aged_nonneg hf k (23+s),err_nn (23+s-1),loss_pos k]
    · exact fun j hj hj' => hh j (by unfold k at hj;omega) hj' (by unfold k at hj;omega)
    · have he := err_late s
      rw [show 22+s+1 = 23+s by omega] at he
      rw [show 23+s-1 = 22+s by omega];exact he

theorem value_floor (hr : 1 ≤ r) (hn : Fine n r L) (hf : TestFn F L) (ht : Flat r F) :
    diffuse n 1 F 1 / 4 ≤ value r F 1 + 33/10^6 := by
  have he : (2*(L+1))/n = 2*((L+1)/n) := by ring
  have hh := ideal_floor hf hn.pos hr
  rw [he] at hh
  linarith only [hh,hn.tail,reference_le hr hn hf ht,err_up r]

theorem nominal (hr : 1 ≤ r) (hf : TestFn F L) (hl : L ≤ (size (2*r+20):ℝ))
    (m : ℕ) : ∃ n, m ≤ n ∧ 0 < n ∧ diffuse n 1 F 1 / 4 ≤ value r F 1 + 33/10^6 := by
  obtain ⟨n,hn,h⟩ := fine_exists r m L
  have ht := flat_top hf ((div_le_div_of_nonneg_right hl (margin_rpos r).le).trans
    ((smooth_budget r).trans (half_le_self (loss_pos _).le)))
  exact ⟨n,hn,h.pos,value_floor hr h hf ht⟩

end
end Sorting.Crown
