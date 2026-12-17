module

public import Sorting.Ordinary

@[expose] public section

/-!
# Requested pivot speeds
-/

namespace Sorting.Lines
noncomputable section
open Finset

def usable (H : ℕ) := Ico (12*H/5+1) (5*H/2)
def desired (H i : ℕ) := 2*(H:ℝ)/i

variable {H J i j : ℕ} {g : ℝ} {v : Finset ℕ} {z : Span}

theorem usable_sub (H : ℕ) : usable H ⊆ speeds H := by
  intro i hi
  rw [usable,mem_Ico] at hi
  rw [speeds,mem_Ico]
  omega

theorem Scale.usable_size (h : Scale H J g) : H ≤ 20*(usable H).card := by
  have he : 100000 ≤ H := Nat.cast_le (α := ℝ) |>.mp (by
    rw [h.h,Nat.cast_ofNat]
    exact h.large (by decide))
  rw [usable,Nat.card_Ico]
  omega

theorem usable_range (hi : i ∈ usable H) : 12*(H:ℝ) ≤ 5*i ∧ 2*(i:ℝ) ≤ 5*H := by
  rw [usable,mem_Ico] at hi
  exact_mod_cast (show 12*H ≤ 5*i ∧ 2*i ≤ 5*H by omega)

theorem usable_pos (hh : 0 < H) (hi : i ∈ usable H) : 0 < (i:ℝ) := by
  rw [usable,mem_Ico] at hi
  exact Nat.cast_pos.mpr (by omega)

theorem desired_range (hh : 0 < H) (hi : i ∈ usable H) :
    4/5 ≤ desired H i ∧ desired H i ≤ 5/6 := by
  have hi' := usable_pos hh hi
  rw [desired,le_div_iff₀ hi',div_le_iff₀ hi']
  constructor <;> linarith only [(usable_range hi).1,(usable_range hi).2]

theorem desired_gap (hh : 0 < H) (hi : i ∈ usable H) (hj : j ∈ usable H)
    (he : i < j) : 2*blur H ≤ desired H i - desired H j := by
  have hi' := usable_pos hh hi
  have hj' := usable_pos hh hj
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr hh
  have he' : (i:ℝ)+1 ≤ j := by exact_mod_cast he
  have h₁ := mul_le_mul (usable_range hi).2 (usable_range hj).2
    (by positivity) (by positivity)
  rw [desired,desired,div_sub_div _ _ hi'.ne' hj'.ne',blur,div_div,
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he' (sq_nonneg (H:ℝ)),h₁,sq_nonneg (H:ℝ)]

theorem Scale.H_big (h : Scale H J g) : 100 ≤ H :=
  Nat.cast_le (α := ℝ) |>.mp (by
    rw [h.h,Nat.cast_ofNat]
    exact le_trans (by norm_num) (h.large (by decide)))

theorem desired_garden (h : Scale H J g) (hv : v ⊆ usable H) (hm : H ≤ 100*v.card) :
    Tourney.Garden v (desired H) (blur H) true := by
  have hh := h.hp
  have he : (H:ℝ) ≤ 100*v.card := by exact_mod_cast hm
  refine ⟨blur_pos hh,blur_size h.H_big,front_density hh
    (by linarith only [he,Nat.cast_nonneg (α := ℝ) v.card]),?_,?_⟩
  · intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact (desired_gap hh (hv hi) (hv hj) h).trans (le_abs_self _)
    · rw [abs_sub_comm];exact (desired_gap hh (hv hj) (hv hi) h).trans (le_abs_self _)
  · intro i hi
    obtain ⟨h₁,h₂⟩ := desired_range hh (hv hi)
    change 2/5 ≤ _ ∧ _
    constructor <;> linarith only [h₁,h₂]

theorem pivot_hit (h : Scale H J g) (hv : v ⊆ usable H)
    (hz : Tourney.Hit v (desired H) (blur H) 1 z) :
    ∃ i ∈ v, z.lo = 0 ∧ Pivot H i g z.hi := by
  obtain ⟨he,i,hi,h₁⟩ := hz
  have hh := h.hp
  obtain ⟨hl,hu⟩ := desired_range hh (hv hi)
  rw [one_mul,mul_one] at h₁
  obtain ⟨h₂,h₃⟩ := abs_le.mp h₁
  refine ⟨i,hi,he,?_,?_,?_⟩
  · linarith only [hl,h₂,blur_size h.H_big]
  · linarith only [hu,h₃,blur_size h.H_big]
  · have hp := Nat.cast_pos (α := ℝ) |>.mpr hh
    have hi' := usable_pos hh (hv hi)
    have hg := h.pos
    have hc := (h.speed (usable_sub _ (hv hi))).2
    have hid : (i:ℝ)/H*z.hi-1 = ((i:ℝ)/H)*(2*z.hi-desired H i)/2 := by
      unfold desired
      field_simp
    rw [hid,abs_div,abs_mul,abs_of_pos (div_pos hi' hp),abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul hc h₁ (abs_nonneg _)
      (by norm_num)) (by norm_num))
    have hq : 1/(H:ℝ) ≤ 1/g^10 := by
      rw [h.h]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h.one (by decide))
    unfold blur
    linarith only [hq,one_div_pos.mpr hp]

end
end Sorting.Lines
