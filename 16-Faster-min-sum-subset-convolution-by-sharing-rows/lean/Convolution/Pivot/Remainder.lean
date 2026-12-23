module

public import Convolution.Pivot.Forms

@[expose] public section
set_option autoImplicit false

/-! If v reduces to z after t halvings, scale their relation by a.
Round the pivot coefficients to give an integer vector with bounded
coordinates, representing a times the value of z. -/

namespace MSSC.Pivot

def rounded (b : Basis) (c z : Vec) (D a : Int) : Vec :=
  fun i => a * z i + lin b (fun j => a*c j / D) i

variable {b : Basis} {v c z x : Vec} {i m : Nat} {D a : Int}

theorem rounded_value (h : zeros m b x) (c z : Vec) (D a : Int) :
    dot m (rounded b c z D a) x = a * dot m z x := by
  unfold rounded
  rw [dot_add,dot_mul,dot_lin h,Int.add_zero]

theorem residual (h : v i = D * z i + lin b c i) (a : Int) :
    D * rounded b c z D a i =
      a * v i - lin b (fun j => a*c j % D) i := by
  simp only [h,rounded,Int.emod_def,lin_diff,lin_mul,Int.mul_add]
  rw [Int.mul_left_comm D a]
  omega

theorem lin_le (b : Basis) (c : Vec) (i : Nat)
    (h : ∀ j, (c j).natAbs ≤ m) :
    (lin b c i).natAbs ≤ m * price b i := by
  apply Nat.le_trans (total_abs ..)
  rw [price,← mass_mul_left]
  apply mass_le
  intro r _
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_right _ (h _)

theorem rounded_le (h : v i = D * z i + lin b c i) (hd : 0 < D)
    (ha : a.natAbs ≤ D.natAbs) :
    (rounded b c z D a i).natAbs ≤ (v i).natAbs + price b i := by
  apply Nat.le_of_mul_le_mul_left _ (Int.natAbs_pos.mpr (by omega : D ≠ 0))
  rw [← Int.natAbs_mul,residual h,Nat.mul_add]
  apply Nat.le_trans (Int.natAbs_sub_le ..)
  rw [Int.natAbs_mul]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ ha) (lin_le _ _ _ ?_)
  intro j
  have h₁ := Int.emod_nonneg (a*c j) (by omega : D ≠ 0)
  have h₂ := Int.emod_lt_of_pos (a*c j) hd
  omega

end MSSC.Pivot
