module

public import Diameter.LayerEngine

@[expose] public section

/-!
# Creating the list of requests to the separator algorithm
-/

namespace Diameter.Analysis

open Planar.QCircuit Carve Opening

def separator (k : Nat) := 8192+1024*((high+2-low+1+1)*height k)

def initPrice (B W k : Nat) :=
  1024*((sizes B W).length+2)*(k+64)+1024*(k+64)

theorem live (B W k : Nat) : 1024*((sizes B W).length*height k) < separator k := by
  rw [separator,sizes_length]
  apply Nat.lt_of_le_of_lt _ (Nat.lt_add_of_pos_left (by decide))
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  scale_cases B W <;> decide

variable {B W k n h f i : Nat} (base : Base B k)
include base

theorem separator_rank : Power B (separator k) 20 := by
  power_setup base
  have : Power B 8192 1 := Power.cap (Nat.le_trans (by decide) base.big)
  have : Power B (high+2-low+1+1) 1 := Power.cap (Nat.le_trans (by decide) base.big)
  unfold separator height Carve.block
  closed_cost

theorem suitable (e : 7 ≤ i) : Scale (target B i) (separator k) := by
  constructor
  · exact Nat.le_add_right ..
  refine Nat.le_trans ?_ (square_lower (B:=B) i)
  apply (separator_rank base).lift base.two
  exact Nat.le_trans (by decide) (Nat.mul_le_mul_right Q e)

theorem nextTarget (i : Nat) : target B i ≤ target B (i+1) := by
  unfold target sizeExp
  exact Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) base.two)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ i)))

theorem legal_tail (i : Nat) : Decreases (separator k) (target B (low+i))
    (levels B i ++ [B^tiny]) := by
  induction i with
  | zero =>
    rw [levels,List.nil_append,Decreases]
    exact ⟨Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) base.two)
      (by decide : tiny ≤ sizeExp (low+0)),suitable base (Nat.le_refl 7),trivial⟩
  | succ i ih =>
    rw [levels_next,List.cons_append,Decreases]
    exact ⟨nextTarget base _,suitable base (Nat.le_trans (by decide) (Nat.le_add_right low i)),ih⟩

set_option maxRecDepth 16384 in
theorem legal_from (big : B^E ≤ h) {j : Nat} (lo : low ≤ j) (hi : sizeExp j ≤ E) :
    Decreases (separator k) h (target B j :: (levels B (j-low) ++ [B^tiny])) := by
  refine ⟨Nat.le_trans (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) base.two) hi) big,
    suitable base (Nat.le_trans (by decide) lo),?_⟩
  exact Eq.mp (congrArg (fun a => Decreases (separator k) (target B a)
    (levels B (j-low) ++ [B^tiny])) (Nat.add_sub_of_le lo)) (legal_tail base (j-low))

theorem legal_sizes (big : B^E ≤ h) : Decreases (separator k) h (sizes B W) := by
  rw [sizes_eq]
  exact legal_from base big (firstFloor B W) (by scale_cases B W <;> decide)

theorem hierarchy_price (size : MapSize B n h f) :
    Power B (Assemble.cost h k+
      (1+(sizes B W).length*(4+layerRate k*allowance h (separator k)))+2) (E+4000) ∧
    Power B (initPrice B W k) 20 := by
  power_setup base
  have := size.darts
  have := separator_rank base
  have : Power B (Planar.QFace.rounds h) 3 := logarithms base size.darts (by decide)
  have : Power B (sizes B W).length 1 :=
    Power.cap (by rw [sizes_length];exact Nat.le_trans (by scale_cases B W <;> decide) base.big)
  constructor
  · unfold Assemble.cost OrbitArray.nameCost OrbitArray.roundsCost Enumeration.fee
      layerRate Carve.rate height Carve.block allowance
    closed_cost
  unfold initPrice
  closed_cost

end Diameter.Analysis
