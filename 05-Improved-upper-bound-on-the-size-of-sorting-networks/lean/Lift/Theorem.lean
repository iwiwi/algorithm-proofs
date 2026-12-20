module

public import Lift.Cover
public import Lift.ReserveLiftTransfer
public import Lift.PolarSweep

/-! # An all-width reduction with slope 6.67 -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit ReserveLiftRate ReserveLiftCover


theorem charge_bound :
    100*periodRateNum (maxCost R0) price ≤ 667*(b0*periodRateDen price) := by
  decide +kernel

/-- One finite condition implies a uniform size bound on all positive
widths. Both the bound and the comparator lists use natural numbers.
The choice of list precedes the dyadic ceiling and the Boolean input. -/
theorem upper_of_tree (h : Condition R0) :
    ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ∃ net : List (Nat × Nat),
      IsSortingNet n net ∧
      ∀ m : Nat, n ≤ 2^m → 100*net.length ≤ 667*n*m + C*n := by
  have hR : 512 ≤ R0 := by decide
  obtain ⟨s,L,hv,hs,hp,hl,hc⟩ := compressor hR h
  have hd : ∀ x : Bits, ∃ w ∈ L,
      2^(R0+18)*deltaDisagree (2^(38*R0)) (applyCEs s x) w ≤ 2^(38*R0) := by
    intro x
    obtain ⟨w,hw,he⟩ := hc x
    exact ⟨w,hw,Nat.le_trans (Nat.mul_le_mul_left _ (deltaDisagree_le_hammingDist _ _ _)) he⟩
  obtain ⟨k,hk⟩ := ReserveLiftTransfer.exists_conditional_transfer_sort
    PolarSweep.hasPrescribedFamilyContractor (K:=38*R0) (by decide) (by decide)
    charge_bound hv hs hp hl hd
  refine ⟨100*k,?_⟩
  intro n hn
  obtain ⟨net,hnet,hcost⟩ := hk n hn
  refine ⟨net,hnet,?_⟩
  intro m hm
  have hle : log2Ceil n ≤ m := by
    apply Nat.le_of_not_lt; intro hgt
    have h₁ := Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : m+1 ≤ log2Ceil n)
    have h₂ := pow2_log2Ceil_lt_two_mul hn
    rw [Nat.pow_succ,Nat.mul_comm] at h₁
    omega
  exact Nat.le_trans hcost (Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _)

end VariableTree
