module

public import Sorting.Live.Schedule

@[expose] public section

/-!
# All populations with a single explicit constant
-/

namespace Sorting.Live
open Finset

noncomputable section


open Pooling (cutoff)
variable {n j : ℕ} {P : Promise n} {r : Finset (Fin n)}

def constant := scale+6

theorem constant_pos : 0 < constant := by unfold constant;linarith only [sp]

theorem natural : ∃ C : ℕ, (C:ℝ) = constant := by
  obtain ⟨c,hc⟩ := scale_nat
  exact ⟨c+6,by rw [Nat.cast_add,hc,Nat.cast_ofNat,constant]⟩

theorem degree_p : 0 < degree := by decide

theorem budget_large {t : ℝ} (ht : scale ≤ t) (hj : 0 < j)
    (hy : (j:ℝ)^(degree:ℝ)⁻¹ ≤ t+1) :
    (j:ℝ)*((scale+4)/t) ≤ constant*(j:ℝ)^(1-(degree:ℝ)⁻¹) := by
  have hp := sp.trans_le ht
  have hh := Nat.cast_pos (α := ℝ) |>.mpr hj
  have hq : 0 < (j:ℝ)^(degree:ℝ)⁻¹ := by positivity
  have he : (scale+4)*(j:ℝ)^(degree:ℝ)⁻¹ ≤ constant*t := by
    unfold constant
    linarith only [ht,scale_first,mul_le_mul_of_nonneg_left hy (by linarith only [sp] : 0 ≤ scale+4)]
  rw [Real.rpow_sub hh,Real.rpow_one,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ hp hq]
  linarith only [mul_le_mul_of_nonneg_left he hh.le]

theorem uniform (hr : Known P r) (hj : j = n-r.card) :
    CanSort P (ent n-ent r.card + constant*(j:ℝ)^(1-(degree:ℝ)⁻¹)) := by
  obtain ⟨w,hw⟩ := scale_nat
  rcases le_total j (w^degree) with h|h
  · apply (binary hr).mono (fun _ h => h)
    rw [show (n:ℝ)-r.card = j by rw [hj,Nat.cast_sub (card_le_n _)]]
    apply add_le_add le_rfl
    by_cases hj0 : j = 0
    · rw [hj0,Nat.cast_zero]
      exact mul_nonneg constant_pos.le (Real.rpow_nonneg le_rfl _)
    have hp := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hj0)
    have he := Real.rpow_le_rpow hp.le
      (show (j:ℝ) ≤ (w:ℝ)^degree by exact_mod_cast h)
        (inv_pos.mpr (Nat.cast_pos.mpr degree_p)).le
    rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) degree_p.ne',hw] at he
    rw [Real.rpow_sub hp, Real.rpow_one, ← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right (he.trans (le_add_of_nonneg_right (by norm_num))) hp.le
  · obtain ⟨ht,hx,hy⟩ := root_bounds degree_p h
    have hz : scale ≤ root j degree := hw ▸ Nat.cast_le.mpr ht
    have hw' := Nat.cast_pos (α := ℝ) |>.mp (hw.symm ▸ sp : (0:ℝ) < w)
    apply (insert hz hx hr hj).mono (fun _ h => h)
    exact add_le_add le_rfl (budget_large hz ((Nat.pow_pos hw').trans_le h) hy)

theorem bound (hr : Known P r) (hj : j = n-r.card) :
    CanSort P (ent n-ent r.card + constant*(j:ℝ)^(1-1/40022:ℝ)) := by
  rw [one_div,show (40022:ℝ) = degree by norm_num [degree]]
  exact uniform hr hj

theorem sort (n : ℕ) : CanSort (n := n) (fun _ => True)
    (ent n+constant*(n:ℝ)^(1-1/40022:ℝ)) := by
  have hu := bound (known_empty (n := n) (fun _ => True)) (j := n) (by simp)
  rwa [card_empty,ent_zero,sub_zero] at hu

theorem excess (n : ℕ) : (D n:ℝ) ≤ constant*(n:ℝ)^(1-1/40022:ℝ) :=
  excess_le (sort n)

end
end Sorting.Live
