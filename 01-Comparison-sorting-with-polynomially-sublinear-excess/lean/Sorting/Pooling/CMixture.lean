module

public import Sorting.Triangle

@[expose] public section

/-!
# The ideal averaging operators including the bottom winner
-/

namespace Sorting.Crown
open Tourney
open Finset

noncomputable section

variable {r n j : ℕ} {F G : ℝ → ℝ} {L : ℝ}

theorem diff_avg (n r : ℕ) (F G : ℝ → ℝ) (x : ℝ) :
    diffuse n r (fun y => (F y + G y)/2) x =
      (diffuse n r F x + diffuse n r G x)/2 :=
  mean.avg2 _ _ _

theorem diff_blend (n r j : ℕ) (F : ℝ → ℝ) :
    diffuse n r (blend n j F) = blend n j (diffuse n r F) := by
  funext x
  unfold blend
  rw [diff_avg,diffuse_comm]

def mix (n : ℕ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, F => F
  | j+1, F => blend n (j+1) (mix n j F)

theorem mix_test (h : TestFn F L) (hn : 0 < n) (j : ℕ) :
    TestFn (mix n j F) L := by
  induction j with
  | zero => exact h
  | succ j ih =>
    exact Triangle.unit_avg ih hn _

theorem diff_mix (n r j : ℕ) (F : ℝ → ℝ) :
    diffuse n r (mix n j F) = mix n j (diffuse n r F) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [mix,mix,diff_blend,ih]

def target (n j : ℕ) (F : ℝ → ℝ) : ℝ := mix n j F 1 / 4

def ideal (n r : ℕ) (F : ℝ → ℝ) :=
  target n (r-1) (diffuse n r F)

theorem target_ceiling (h : TestFn F L) (hn : 0 < n) (j : ℕ) :
    target n j F ≤ 1 := by
  have hh := ((mix_test h hn j).unit 1 ⟨zero_le_one,le_rfl⟩).2
  unfold target
  linarith only [hh]

theorem target_step (n j : ℕ) (F : ℝ → ℝ) :
    target n (j+1) F = (target n (j) F + ideal n (j+1) F)/2 := by
  rw [ideal,show j+1-1 = j from rfl,target,target,target,mix,blend,diff_mix]
  ring

theorem ideal_step (h : TestFn F L) (hn : 0 < n) (j : ℕ) :
    ideal n (j+1) F ≤ ideal n (j+2) F + (2*(L+1))/n := by
  have hb := Triangle.balance (mix_test h hn (j)) hn (j+1)
  change ideal n (j+1) F ≤ ideal n (j+2) F + _
  rw [ideal,ideal,show j+1-1 = j from rfl,show j+2-1 = j+1 from rfl,target,target,
    ← diff_mix,← diff_mix,show mix n (j+1) F = blend n (j+1) (mix n (j) F) from rfl]
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [← sub_le_iff_le_add',le_div_iff₀ hp] at hb ⊢
  linarith only [hb,h.nn]

theorem ideal_floor (h : TestFn F L) (hn : 0 < n) (hr : 1 ≤ r) :
    diffuse n 1 F 1 / 4 ≤ ideal n r F + (r:ℝ)*((2*(L+1))/n) := by
  have he : 0 ≤ (2*(L+1))/n := by have := h.nn;positivity
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  rw [Nat.add_comm]
  induction j with
  | zero =>
    have hh : ideal n 1 F = diffuse n 1 F 1 / 4 := rfl
    rw [Nat.zero_add,hh]
    exact le_add_of_nonneg_right (by positivity)
  | succ j ih =>
    rw [show j+1+1 = j+2 by omega,Nat.cast_add,Nat.cast_ofNat]
    push_cast at ih
    linarith only [ih,ideal_step h hn j]

end
end Sorting.Crown
