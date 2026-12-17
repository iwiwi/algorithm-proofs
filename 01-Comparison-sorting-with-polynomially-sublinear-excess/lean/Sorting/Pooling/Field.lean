module

public import Sorting.Pooling.Contribute

@[expose] public section

/-!
# The first two searches and the subdivision supply the desired profiles
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical
variable {Z h : ℝ} {a d : Tile h} {j : ℕ}

def goal (Z : ℝ) (j : ℕ) (a : Tile h) :=
  if On Z j a then h*width h*target Z j a.1 a.2.1.x a.2.2.x else 0

theorem On.target_nn (ha : On Z j a) (hz : Scale Z) (hj : j ≤ 6) :
    0 ≤ target Z j a.1 a.2.1.x a.2.2.x :=
  mul_nonneg (mul_nonneg (by linarith only [(coeff_range hj).1]) ha.1.unit.1)
    (weight_pos hz.pos (ha.2.pos hz) _).le

theorem On.target_high (ha : On Z j a) (hz : Scale Z) (hj : j ≤ 6) :
    target Z j a.1 a.2.1.x a.2.2.x ≤ 10^11 := by
  have hp := ha.2.pos hz
  have hu := (weight_upper hz.pos hp a.1).trans
    (show 1/a.2.2.x ≤ 10^11 by rw [div_le_iff₀ hp];linarith only [(ha.2.range hz).1])
  have hm : coeff j*field j a.2.1.x ≤ 1 :=
    (mul_le_of_le_one_left ha.1.unit.1 ((coeff_range hj).2.trans (by norm_num))).trans ha.1.unit.2
  exact (mul_le_of_le_one_left (weight_pos hz.pos hp _).le hm).trans hu

theorem goal_on (ha : 0 < goal Z j a) : On Z j a := by
  by_contra hn
  rw [goal,ite_eq_right hn] at ha
  exact lt_irrefl _ ha

namespace Setup
variable (s : Setup Z h)
include s

theorem goal_nn (hj : j ≤ 6) (a : Tile h) : 0 ≤ goal Z j a := by
  rw [goal]
  split
  next ha => exact mul_nonneg (mul_nonneg s.hp.le s.wp.le) (ha.target_nn s.scale hj)
  next => exact le_rfl

theorem goal_small (hj : j ≤ 6) (a : Tile h) : goal Z j a ≤ h*width h*10^11 := by
  rw [goal]
  split
  next ha => exact mul_le_mul_of_nonneg_left (ha.target_high s.scale hj) (mul_nonneg s.hp.le s.wp.le)
  next => exact mul_nonneg (mul_nonneg s.hp.le s.wp.le) (by norm_num)

theorem goal_prev (ha : On Z (j+1) a) (hj : j+1 ≤ 6) (hs : d.1 = a.1)
    (hc : |d.2.1.x-a.2.1.x| ≤ 1/10^6) (hl : |d.2.2.x-a.2.2.x| ≤ 1/10^18) :
    On Z j d ∧ goal Z (j+1) a ≤ goal Z j d := by
  obtain ⟨h₁,he⟩ := slide ha.1 hc
  obtain ⟨h₂,hu⟩ := ha.2.previous s.scale hj hl
  have hd : On Z j d := ⟨h₁,hs.symm ▸ h₂⟩
  refine ⟨hd,?_⟩
  rw [goal,goal,ite_eq_left ha,ite_eq_left hd,hs,target,target,
    mul_right_comm (coeff j),mul_right_comm (coeff (j+1))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hu he ha.1.unit.1
    (mul_nonneg (by linarith only [(coeff_range (show j ≤ 6 by omega)).1])
      (weight_pos s.scale.pos (h₂.pos s.scale) _).le)) (mul_nonneg s.hp.le s.wp.le)

theorem pool : goal Z 0 ≤ move s.second s.divide := by
  intro a
  by_cases ha : On Z 0 a
  · have hl := ha.2.range s.scale
    have he := initial ha.1 hl.1 hl.2
    let L := h*width h*(coeff 0*weight a.1 Z a.2.2.x)
    have hp : 0 ≤ L := mul_nonneg (mul_nonneg s.hp.le s.wp.le)
      (mul_nonneg (by rw [coeff_zero];norm_num)
        (weight_pos s.scale.pos (ha.2.pos s.scale) _).le)
    rw [goal,ite_eq_left ha,target,mul_right_comm (coeff 0),←mul_assoc]
    change L * field 0 a.2.1.x ≤ _
    apply le_trans (mul_le_mul_of_nonneg_left he hp)
    simp_rw [point_quota,mul_sum]
    rw [sum_sigma']
    apply s.divide_kernel.lower s.second_cap.1 a _ (s.no_reuse ha)
    intro z hz
    exact s.source_lower ha (mem_sigma.mp hz).1 (mem_sigma.mp hz).2
  · rw [goal,ite_eq_right ha]
    exact move_nn s.divide_kernel s.second_cap.1 a

theorem pool_cap : Capped (goal (h := h) Z 0) (1/16) :=
  s.divide_kernel.transfer s.second_cap s.pool (s.goal_nn (by decide))

end Setup

end
end Sorting.Pooling.Fold
