module

public import Lift.Cut

/-! # The minority estimate at the root -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit


variable {R n N A : Nat}

theorem exp_aux (t : Nat) : (512+t)*2^133 ≤ 2^(512+t) := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [← Nat.add_assoc, Nat.pow_succ 2 (512+t), Nat.succ_mul]
    have hp : 2^133 ≤ (512+t)*2^133 := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.mul_two]; exact Nat.add_le_add ih (Nat.le_trans hp ih)

theorem scale_bound (hR : 512 ≤ R) : (32*R)*threshold R*16 ≤ scale R := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hR
  have hh : R*2^133 ≤ 2^R := ht.symm ▸ exp_aux t
  calc
    _ = (R*2^133*2^R)*16 := by
      unfold threshold
      rw [Nat.pow_add 2 R 128,show 2^133 = 32*2^128 by decide +kernel]
      ac_rfl
    _ ≤ (2^R*2^R)*16 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)
    _ = scale R := by rw [scale,Nat.two_mul,Nat.pow_add,Nat.mul_comm 16]

theorem Limit.root (hR : 512 ≤ R) (ha : A ≤ 9*scale R*n)
    (hl : Limit R (32*R) n 1 A N) : 2^(R+18)*N ≤ n := by
  have hi : N*threshold R*scale R ≤ 2^43*(A+(32*R)*threshold R*16*n) := by
    apply Rat.natCast_le_natCast.mp
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_pow,Rat.natCast_ofNat]
    simpa only [Limit,Rat.one_mul,Rat.natCast_mul,Rat.natCast_ofNat] using hl
  have hs := Nat.mul_le_mul_right n (scale_bound hR)
  have h₀ : 0 < scale R := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_right (c:=2^110*scale R) _ (Nat.mul_pos (by decide) h₀)
  calc
    _ = N*threshold R*scale R := by
      rw [threshold,show R+128=R+18+110 by omega, Nat.pow_add 2 (R+18) 110]
      rw [Nat.mul_comm (2^(R+18)) N,← Nat.mul_assoc,← Nat.mul_assoc]
    _ ≤ 2^43*(A+(32*R)*threshold R*16*n) := hi
    _ ≤ 2^43*((9*scale R)*n + scale R*n) := Nat.mul_le_mul_left _ (Nat.add_le_add ha hs)
    _ = (2^43*10)*(scale R*n) := by
      rw [Nat.mul_assoc 9,← Nat.succ_mul, Nat.mul_assoc]
    _ ≤ 2^110*(scale R*n) := Nat.mul_le_mul_right _ (by decide)
    _ = n*(2^110*scale R) := by rw [← Nat.mul_assoc,Nat.mul_comm n]

end VariableTree
