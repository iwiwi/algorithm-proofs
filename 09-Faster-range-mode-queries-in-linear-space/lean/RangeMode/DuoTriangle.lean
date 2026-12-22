module

public import RangeMode.PatchCost
public import RangeMode.Footprint

@[expose] public section

namespace RangeMode.Duo
open Probe Patch

/-- The number of representations of a digit sum by two digits below C. -/
def ways (C z : Nat) : Nat := if z < C then z+1 else 2*C-1-z

theorem ways_pos {x y C : Nat} (hx : x < C) (hy : y < C) : 0 < ways C (x+y) := by
  unfold ways; split <;> omega

theorem ways_max (C z : Nat) : ways C z ≤ C := by
  unfold ways; split <;> omega

theorem total_shift (n : Nat) (f : Nat → Nat) :
    total (n+1) f = f 0 + total n (fun i => f (i+1)) := by
  rw [Nat.add_comm,Mix.total_plus,show total 1 f = f 0 by simp [total]]
  simp only [Nat.add_comm 1]

theorem total_rev (n : Nat) (f : Nat → Nat) :
    total n (fun i => f (n-1-i)) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_shift,total,Nat.add_comm (total n f)]
    simp only [Nat.add_sub_cancel,Nat.sub_zero]
    congr 1
    refine Eq.trans (total_congr ?_) ih
    intro i _
    congr 1
    omega

theorem triangular (C : Nat) (f : Nat → Nat) :
    total (2*C) (fun z => f (ways C z)) =
      total C (fun i => f (i+1)) + total C f := by
  rw [Nat.two_mul,Mix.total_plus]
  congr 1
  · exact total_congr fun i hi => by simp [ways,hi]
  · refine Eq.trans (total_congr ?_) (total_rev C f)
    intro i hi
    congr 1
    unfold ways; split <;> omega

theorem total_numbers (n : Nat) : 2 * total n (fun i => i+1) = n^2+n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,Nat.mul_add,ih]; grind

theorem total_ways (C : Nat) :
    total (2*C) (fun z => ways C z) = C^2 := by
  have ht := triangular C (fun i => i)
  have hs := total_shift C (fun i => i)
  rw [total] at hs
  have he := total_numbers C
  omega

theorem larger_total {m n : Nat} (h : m ≤ n) (f : Nat → Nat) : total m f ≤ total n f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Mix.total_plus]; omega

theorem cut_shift (C X Y : Nat) (hy : 0 < Y) :
    total C (fun i => if (i+1)*Y < X then i+1 else 0) ≤ total (X/Y) (fun i => i+1) := by
  let F := fun i => if (i+1)*Y < X then i+1 else 0
  apply Nat.le_trans (larger_total (Nat.le_add_left C (X/Y)) F)
  rw [Mix.total_plus]
  have he : total C (fun i => F (X/Y+i)) = 0 := by
    rw [← Nat.mul_zero C,← total_const]
    apply total_congr
    intro i _
    unfold F
    split
    · rename_i h
      have := (Nat.le_div_iff_mul_le hy).mpr (Nat.le_of_lt h)
      omega
    · rfl
  rw [he,Nat.add_zero]
  exact total_le (fun i _ => by unfold F; split <;> omega)

theorem cut_sum (C X Y : Nat) (hy : 0 < Y) :
    total (2*C) (fun z => if ways C z*Y < X then ways C z else 0) ≤
      (X/Y)^2 + X/Y := by
  let F := fun v => if v*Y < X then v else 0
  rw [triangular C F,← total_numbers,Nat.two_mul]
  apply Nat.add_le_add (cut_shift C X Y hy)
  apply Nat.le_trans (larger_total (Nat.le_succ _) F)
  rw [total_shift,show F 0 = 0 by simp [F],Nat.zero_add]
  exact cut_shift C X Y hy

theorem tail_bound (C X Y : Nat) (hy : 0 < Y) :
    Y^2 * total (2*C) (fun z => if ways C z*Y < X then ways C z else 0) ≤
      X^2 + X*Y := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (cut_sum C X Y hy))
  have he := Nat.mul_div_le X Y
  rw [Nat.mul_add,← Nat.mul_pow,show Y^2*(X/Y) = Y*(X/Y)*Y by grind]
  exact Nat.add_le_add (Nat.pow_le_pow_left he _) (Nat.mul_le_mul_right _ he)

end RangeMode.Duo
