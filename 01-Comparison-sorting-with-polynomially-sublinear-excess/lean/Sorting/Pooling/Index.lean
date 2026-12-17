module

public import Sorting.Pooling.SlotGame
public import Sorting.Pooling.Divide

@[expose] public section

/-!
# A bank of distinct speeds and disjoint intervals of pivot lengths
-/

namespace Sorting.Pooling.Gear
open Finset

noncomputable section


open scoped Classical
abbrev Index (H : ℕ) := Fin (H/46)
def key {H : ℕ} (i : Index H) := (2056*H)/1000 + 1 + i.val
def pitch {H : ℕ} (i : Index H) := (H:ℝ)/key i
def gap (H : ℕ) := 1/(10*(H:ℝ))

variable {H : ℕ} {i k : Index H}

theorem key_strict (hi : i < k) : key i < key k := Nat.add_lt_add_left hi _
theorem key_inj (H : ℕ) : Function.Injective (@key H) := by
  intro i k he
  exact Fin.ext (Nat.add_left_cancel he)

variable (h : 100000 ≤ H)

include h
theorem hp : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
theorem huge : 100000 ≤ (H:ℝ) := by exact_mod_cast h

theorem many : 21*(H:ℝ) ≤ 1000*Fintype.card (Index H) := by
  rw [Fintype.card_fin]
  exact_mod_cast show 21*H ≤ 1000*(H/46) by omega

omit h in
theorem between (i : Index H) : 2056*(H:ℝ) ≤ 1000*key i ∧
    1000*(key i:ℝ) ≤ 2078*H := by
  have ht := i.isLt
  exact_mod_cast show 2056*H ≤ 1000*key i ∧ 1000*key i ≤ 2078*H by
    unfold key;omega

theorem kp (i : Index H) : 0 < (key i:ℝ) := by linarith only [(between i).1,hp h]

theorem speeds (i : Index H) : key i ∈ Lines.speeds H := by
  have ht := i.isLt
  rw [Lines.speeds,mem_Ico,key];omega

theorem pitch_bounds (i : Index H) :
    4811/10000 ≤ pitch i ∧ pitch i ≤ 4869/10000 := by
  rw [pitch,le_div_iff₀ (kp h i),div_le_iff₀ (kp h i)]
  constructor <;> linarith only [(between i).1,(between i).2,hp h]

theorem pitch_sep (hi : i < k) : pitch k+gap H ≤ pitch i := by
  have ht := Nat.cast_le (α := ℝ) |>.mpr (key_strict hi)
  rw [Nat.cast_succ] at ht
  have h₁ : (key k:ℝ)*key i ≤ (3*(H:ℝ))*(3*H) :=
    mul_le_mul (by linarith only [(between k).2,hp h])
      (by linarith only [(between i).2,hp h]) (kp h i).le (by have := hp h;positivity)
  have := hp h
  have := kp h k
  have := kp h i
  rw [pitch,pitch,gap]
  field_simp
  linarith only [h₁,mul_le_mul_of_nonneg_right ht (sq_nonneg (H:ℝ)),sq_nonneg (H:ℝ)]

def bank : Crown.Request (Index H) 1 where
  s := univ
  lo := pitch
  hi i := pitch i+gap H
  fraction _ := 1
  np := zero_lt_one
  ok i _ := by
    have := hp h
    have ht : gap H ≤ 1/10000 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [huge h])
    exact ⟨by linarith only [(pitch_bounds h i).1],
      le_add_of_nonneg_right (by unfold gap;positivity),
      by linarith only [ht,(pitch_bounds h i).2]⟩
  frac _ _ := ⟨zero_le_one,le_rfl⟩
  cap x := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le_one.mpr
    apply card_le_one.mpr
    intro i hi k hk
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hk).2
    rcases lt_trichotomy i k with he|he|he
    · exact False.elim (h₂.2.not_ge ((pitch_sep h he).trans h₁.1))
    · exact he
    exact False.elim (h₁.2.not_ge ((pitch_sep h he).trans h₂.1))


theorem low (i : Index H) : 9/100 ≤ H*Fold.distribute (bank h) id i := by
  rw [Fold.distribute,scatter_id _ _ (show i ∈ (bank h).s from mem_univ _)]
  have ht := Fold.request_lb (bank h) (show i ∈ (bank h).s from mem_univ _)
  change 2*pitch i*(pitch i+gap H-pitch i)*1/1^2 ≤ _ at ht
  have he : (H:ℝ)*gap H = 1/10 := by have := hp h;unfold gap;field_simp
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (hp h).le)
  linarith only [congrArg (fun x : ℝ => x*pitch i) he,(pitch_bounds h i).1]

theorem pivot {g U δ : ℝ} (ht : δ ≤ 1/100000) (hl : 6*δ ≤ 1/g^10)
    (hi : |U-pitch i| ≤ 2*δ) :
    High.Pivot H (key i) g U := by
  have h₁ := abs_le.mp hi
  have h₂ := pitch_bounds h i
  refine ⟨by linarith only [ht,h₁.1,h₂.1],by linarith only [ht,h₁.2,h₂.2],?_⟩
  have he : (key i:ℝ)/H*pitch i = 1 := by have := hp h;have := kp h i;unfold pitch;field_simp
  have hp' := hp h
  have hm : (key i:ℝ)/H ≤ 3 := (div_le_iff₀ hp').mpr (by linarith only [(between i).2,hp'])
  rw [←he,←mul_sub,abs_mul,abs_of_pos (div_pos (kp h i) hp')]
  exact (mul_le_mul hm hi (abs_nonneg _) (by norm_num)).trans (by rw [he];linarith only [hl])


end
end Sorting.Pooling.Gear
