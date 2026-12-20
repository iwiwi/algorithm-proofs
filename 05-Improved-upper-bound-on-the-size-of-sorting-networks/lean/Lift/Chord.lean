module

public import Lift.Limits

/-! # Two logarithm bounds from rational sums -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

theorem embed_nn {x : Rat} (h : 0≤x) : 0 ≤ ofRat x := ofRat_le_ofRat.mpr h

theorem embed_pos {x : Rat} (h : 0<x) : 0 < ofRat x :=
  fun e => absurd (ofRat_le_ofRat.mp (show ofRat x ≤ ofRat 0 from e)) (by grind)

theorem mul_le_left {x y z : QReal} (h : x ≤ y) (g : 0 ≤ z) : z*x ≤ z*y :=
  Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left h g

theorem mul_le_right {x y z : QReal} (h : x ≤ y) (g : 0 ≤ z) : x*z ≤ y*z :=
  Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right h g

theorem mul_nn {x y : QReal} (h : 0 ≤ x) (g : 0 ≤ y) : 0 ≤ x*y :=
  Lean.Grind.OrderedRing.mul_nonneg h g

theorem embed_zero : ofRat 0 = 0 := rfl
theorem embed_one : ofRat 1 = 1 := rfl
theorem embed_two : ofRat 2 = 2 := rfl

private def chord (x : Rat) := (x-x⁻¹)/2

private theorem chord_inc {x y : Rat} (hx : 1≤x) (hy : x ≤ y) :
    (y-x)/y ≤ chord y - chord x := by
  have h₁ : 0 < x := by grind
  have h₂ : 0 < y := by grind
  have h₃ := Rat.mul_inv_cancel x (Rat.ne_of_gt h₁)
  have h₄ := Rat.mul_inv_cancel y (Rat.ne_of_gt h₂)
  have h₅ := Rat.mul_nonneg (show 0 ≤ y-x by grind) (Rat.le_of_lt h₁)
  have he : 0 ≤ x*y + 1-2*x := by
    have := Rat.mul_nonneg (show 0 ≤ x-1 by grind) (show 0 ≤ x-1 by grind)
    grind
  apply (rat_div_le_iff h₂).mpr
  have hc := Rat.mul_nonneg he (show 0 ≤ y-x by grind)
  have ht : (y-x)*x ≤ (chord y-chord x)*y*x := by
    have eq : (chord y-chord x)*y*x = (y-x)*x+(x*y+1-2*x)*(y-x)/2 := by
      unfold chord
      grind
    rw [eq]; grind
  exact Rat.le_of_mul_le_mul_right ht h₁

private theorem chord_sum {z : Rat} (hz : 1 ≤ z) {n : Nat} (hn : 0<n) :
    darbouxLo 1 z n ≤ chord z := by
  let h := (z-1)/(n:Rat)
  have hN := rat_natCast_pos hn
  have hh : 0 ≤ h := rat_div_nonneg (by grind) hN
  have he : (n:Rat)*h=z-1 := by rw [Rat.mul_comm]; exact rat_div_mul_cancel (Rat.ne_of_gt hN)
  let t := fun j : Nat => 1+(j:Rat)*h
  have hlast : t n = z := by unfold t; grind
  have hall : ∀ j : Nat, 1 ≤ t j := by
    intro j
    have := Rat.mul_nonneg (rat_natCast_nonneg j) hh
    unfold t; grind
  have hinc : ∀ j, t (j+1) = t j+h := by
    intro j
    unfold t; rw [Rat.natCast_add,Rat.natCast_ofNat];grind
  have hz0 : chord (t 0) = 0 := by
    have : t 0=1 := by unfold t; rw [Rat.natCast_ofNat];grind
    rw [this]; decide +kernel
  have hs := sumRange_telescope n (fun j => chord (t j))
  rw [hlast,hz0,show chord z-0=chord z by grind] at hs
  rw [← hs]
  apply sumRange_mono
  intro j _
  have h₁ := hall (j+1)
  have h₂ : t j ≤ t (j+1) := by rw [hinc]; grind
  have hp : 0<t (j+1) := by grind
  have hu : (n:Rat)*1 + ((j+1:Nat):Rat)*(z-1) = (n:Rat)*t (j+1) := by unfold t; grind
  rw [hu, ← he, rat_mul_div_mul_left (Rat.ne_of_gt hN) (Rat.ne_of_gt hp)]
  have hv := chord_inc (hall j) h₂
  rw [show t (j+1)-t j=h by rw [hinc];grind] at hv
  exact hv

theorem log_high {x : Rat} (hx : 1 ≤ x) :
    ln x ≤ ofRat (x-1 - (x-1)^2/(2*x)) := by
  have h : 0 < x := by grind
  have hi := Rat.mul_inv_cancel x (Rat.ne_of_gt h)
  have ce : x-1 - (x-1)^2/(2*x) = chord x := by
    have he : ((x-1)^2/(2*x))*(2*x)=(x-1)^2 := rat_div_mul_cancel (by grind)
    unfold chord
    grind
  rw [ce, ln_of_ge_one hx]
  intro e he
  refine ⟨0,fun n _ => ?_⟩
  change darbouxLo 1 x (n+1) ≤ chord x+e
  have := chord_sum hx (Nat.succ_pos n)
  grind

theorem log_low {x : Rat} (hx : 0 < x) (hl : x≤1) :
    ln x ≤ ofRat (x-1 - (1-x)^2/2) := by
  have hn : 0 ≤ 1-x := by grind
  have h := neg_ln_one_sub_ge_sum6 hn (by grind)
  rw [show 1-(1-x)=x by grind] at h
  have hp : ofRat (1-x+(1-x)^2/2) ≤ - ln x := by
    refine le_trans (ofRat_le_ofRat.mpr ?_) h
    have h₃ := rat_pow_nonneg hn 3
    have h₄ := rat_pow_nonneg hn 4
    have h₅ := rat_pow_nonneg hn 5
    have h₆ := rat_pow_nonneg hn 6
    grind
  rw [show x-1-(1-x)^2/2= -(1-x+(1-x)^2/2) by grind,ofRat_neg]
  grind

end VariableTree.Analysis
