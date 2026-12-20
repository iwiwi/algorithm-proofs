module

public import Lift.Endpoint

/-! # The two endpoints of a shuffled matching -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


variable {d m j n : Nat}

noncomputable def below (d m : Nat) (p q : DataAt j)
    (x y : Word (2*width (d+j) m)) (π : Shuffle (2*width (d+j) m)) :=
  let a := leftHalf (x ∘ π)
  let b := rightHalf (x ∘ π)
  let c := leftHalf (y ∘ π)
  let e := rightHalf (y ∘ π)
  discount (lowMask π x y) * (endpoint d m p (zeroWord _) a (intersect b c) * endpoint d m q a b e)

noncomputable def above (d m : Nat) (p q : DataAt j)
    (x y : Word (2*width (d+j) m)) (π : Shuffle (2*width (d+j) m)) :=
  let a := leftHalf (x ∘ π)
  let b := rightHalf (x ∘ π)
  let c := leftHalf (y ∘ π)
  let e := rightHalf (y ∘ π)
  discount (highMask π x y) * (endpoint d m p a c e * endpoint d m q (unite c b) e (fullWord _))

def lowV (d m : Nat) (p : DataAt j) := (2:Rat)⁻¹ * zGain d m p (load p)
def lowW (d m : Nat) (p q : DataAt j) := zGain d m q (load q-load p)
def highV (d m : Nat) (q : DataAt j) := (2:Rat)⁻¹ * oGain d m q (width (d+j) m-load q)
def highW (d m : Nat) (p q : DataAt j) := oGain d m p (load q-load p)

theorem low_range {p q : DataAt j} (hp : feasible d m p) (hq : feasible d m q) :
    0 < lowV d m p ∧ lowV d m p ≤ 1/2 ∧ 0 ≤ lowW d m p q ∧ lowW d m p q ≤ 1 := by
  have hu := zGain_range hp _ (Nat.le_refl _)
  have hv := zGain_range hq _ (Nat.sub_le _ (load p))
  unfold lowV lowW
  have h : (2:Rat)⁻¹=1/2 := by decide +kernel
  rw [h]; grind

theorem high_range {p q : DataAt j} (hp : feasible d m p) (hq : feasible d m q) :
    0 < highV d m q ∧ highV d m q ≤ 1/2 ∧ 0 ≤ highW d m p q ∧ highW d m p q ≤ 1 := by
  have hu := oGain_range hq _ (Nat.le_refl _)
  have hv := oGain_range hp _ (Nat.sub_le_sub_right (feasible_bound hq) (load p))
  unfold highV highW
  have h : (2:Rat)⁻¹=1/2 := by decide +kernel
  rw [h]; grind

theorem discount_eq (x : Word n) : discount x = ((2:Rat)⁻¹)^weight x := by
  have he := power_cancel (by decide : (0:Rat)<2) (weight x)
  have hh := Rat.inv_mul_cancel _ (Rat.ne_of_gt (rat_pow_pos (by decide : (0:Rat)<2) (weight x)))
  rw [discount,expense,Rat.natCast_pow,Rat.natCast_ofNat]
  have := congrArg (fun z : Rat => ((2:Rat)^weight x)⁻¹*z) he
  rw [← Rat.mul_assoc,hh,Rat.one_mul,Rat.mul_one] at this
  exact this.symm

theorem below_le {p q : DataAt j} (hp : feasible d m p) (hq : feasible d m q)
    (hj : j ≤ 1) (x y : Word (2*width (d+j) m)) (h : Under x y)
    (π : Shuffle (2*width (d+j) m))
    (ha : weight (leftHalf (x ∘ π)) = load p) (hb : weight (rightHalf (x ∘ π))=load q) :
    below d m p q x y π ≤ (paid d m p * paid d m q) *
      pairs (toll (lowV d m p) (lowW d m p q)) (lows x y ∘ π) := by
  have hu := endpoint_low hp hj (zeroWord _) _
    (intersect (rightHalf (x ∘ π)) (leftHalf (y ∘ π))) ha
  have hv := endpoint_low hq hj (leftHalf (x ∘ π)) _ (rightHalf (y ∘ π)) hb
  rw [source_full,ha,low_targets] at hu
  have he : sources (leftHalf (x ∘ π)) (rightHalf (x ∘ π)) = load q-load p := by
    exact (count_gaps _ _ (ordered _)).trans (by rw [ha,hb])
  rw [he] at hv
  have hh := Rat.mul_le_mul_of_nonneg_left (cap_mul hu hv
    (endpoint_nn _ _ _ _) (endpoint_nn _ _ _ _)) (discount_nn (lowMask π x y))
  apply Rat.le_trans hh
  rw [discount_eq,toll_count,(flags_low π x y h).1,(flags_low π x y h).2,lowV,power_product,lowW]
  unfold targets hole
  grind

theorem above_le {p q : DataAt j} (hp : feasible d m p) (hq : feasible d m q)
    (hj : j ≤ 1) (x y : Word (2*width (d+j) m)) (h : Under x y)
    (π : Shuffle (2*width (d+j) m))
    (ha : weight (leftHalf (y ∘ π)) = load p) (hb : weight (rightHalf (y ∘ π))=load q) :
    above d m p q x y π ≤ (paid d m p * paid d m q) *
      pairs (toll (highV d m q) (highW d m p q)) (highs x y ∘ π) := by
  have hu := endpoint_high hp hj (leftHalf (x ∘ π)) _ (rightHalf (y ∘ π)) ha
  have hv := endpoint_high hq hj
    (unite (leftHalf (y ∘ π)) (rightHalf (x ∘ π))) _ (fullWord _) hb
  rw [target_full,hb,high_sources] at hv
  have he : targets (leftHalf (y ∘ π)) (rightHalf (y ∘ π)) = load q-load p := by
    exact (count_gaps _ _ (ordered _)).trans (by rw [ha,hb])
  rw [he] at hu
  have hh := Rat.mul_le_mul_of_nonneg_left (cap_mul hu hv
    (endpoint_nn _ _ _ _) (endpoint_nn _ _ _ _)) (discount_nn (highMask π x y))
  apply Rat.le_trans hh
  rw [discount_eq,toll_count,(flags_high π x y h).1,(flags_high π x y h).2,highV,power_product,highW]
  unfold sources hole
  grind

end Sampling
end Profiles
end VariableTree
