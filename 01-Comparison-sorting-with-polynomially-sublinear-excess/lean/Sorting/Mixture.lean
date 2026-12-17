module

public import Sorting.Triangle

@[expose] public section

/-!
# The reference tournament in a single variable

A winner follows one of two children with equal weight. The product of
the resulting one-step averaging operators telescopes by the identity
in Triangle.lean. Thus the ideal credit is governed by ranks one and
two alone, no matter how high the tournament starts.
-/

namespace Sorting.Tourney
noncomputable section
open Finset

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
  | 1, F => diffuse n 1 F
  | j+2, F => blend n (j+2) (mix n (j+1) F)

theorem mix_test (h : TestFn F L) (hn : 0 < n) (j : ℕ) :
    TestFn (mix n j F) L := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rcases j with _|j
    · exact h.diff hn 1
    · exact Triangle.unit_avg ih hn _

theorem diff_mix (n r j : ℕ) (F : ℝ → ℝ) :
    diffuse n r (mix n j F) = mix n j (diffuse n r F) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rcases j with _|j
    · exact funext (diffuse_comm _ _ _ _ _)
    · rw [mix,mix,diff_blend,ih]

def target (n j : ℕ) (F : ℝ → ℝ) : ℝ := mix n j F 1 / 8

def ideal (n r : ℕ) (F : ℝ → ℝ) :=
  target n (r-1) (diffuse n r F)

theorem target_ceiling (h : TestFn F L) (hn : 0 < n) (j : ℕ) :
    target n j F ≤ 1 := by
  have hh := ((mix_test h hn j).unit 1 ⟨zero_le_one,le_rfl⟩).2
  unfold target
  linarith only [hh]

theorem target_step (n j : ℕ) (F : ℝ → ℝ) :
    target n (j+2) F = (target n (j+1) F + ideal n (j+2) F)/2 := by
  rw [ideal,show j+2-1 = j+1 from rfl,target,target,target,mix,blend,diff_mix]
  ring

theorem ideal_step (h : TestFn F L) (hn : 0 < n) (j : ℕ) :
    ideal n (j+2) F ≤ ideal n (j+3) F + (L+1)/n := by
  have hb := Triangle.balance (mix_test h hn (j+1)) hn (j+2)
  change ideal n (j+2) F ≤ ideal n (j+3) F + _
  rw [ideal,ideal,show j+2-1 = j+1 from rfl,show j+3-1 = j+2 from rfl,target,target,
    ← diff_mix,← diff_mix,show mix n (j+2) F = blend n (j+2) (mix n (j+1) F) from rfl]
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [← sub_le_iff_le_add',le_div_iff₀ hp] at hb ⊢
  linarith only [hb,h.nn]

theorem ideal_floor (h : TestFn F L) (hn : 0 < n) (hr : 2 ≤ r) :
    diffuse n 2 (diffuse n 1 F) 1 / 8 ≤ ideal n r F + (r:ℝ)*((L+1)/n) := by
  have he : 0 ≤ (L+1)/n := by have := h.nn;positivity
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  rw [Nat.add_comm]
  induction j with
  | zero =>
    have hh : ideal n 2 F = diffuse n 2 (diffuse n 1 F) 1 / 8 := by
      change diffuse n 1 (diffuse n 2 F) 1 / 8 = _
      rw [diffuse_comm]
    rw [Nat.zero_add,hh]
    exact le_add_of_nonneg_right (by positivity)
  | succ j ih =>
    rw [show j+1+2 = j+3 by omega,Nat.cast_add,Nat.cast_ofNat]
    push_cast at ih
    linarith only [ih,ideal_step h hn j]

end
end Sorting.Tourney
