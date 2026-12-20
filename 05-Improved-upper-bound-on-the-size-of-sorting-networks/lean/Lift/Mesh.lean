module

public import Lift.BoxBound

/-! # Removing a quadratic error by subdivision -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Series

open Scales

variable {x y r u v k : Rat}

private def Local (F : Rat → QReal) (r k : Rat) :=
  ∀ a b, 0≤a → a≤b → b≤r → F b-F a ≤ ofRat (k*(b-a)^2)

private theorem refine_once {F : Rat → QReal} {l : Rat} (e : Local F r k)
    (h : k≤2*l) : Local F r l := by
  intro a b ha hab hb
  let m := (a+b)/2
  have hm : a≤m := by unfold m;grind
  have hm' : m≤b := by unfold m;grind
  have h₀ := e a m ha hm (by grind)
  have h₁ := e m b (by grind) hm' hb
  have ht := Rat.mul_le_mul_of_nonneg_right h
    (rat_pow_nonneg (show 0≤b-a by grind) 2)
  have h₂ : k*(m-a)^2 + k*(b-m)^2 ≤ l*(b-a)^2 := by unfold m;grind
  have h₃ := ofRat_le_ofRat.mpr h₂
  rw [ofRat_add] at h₃
  grind

/-- A uniform second order error bound for all rational subintervals
implies monotonicity between the endpoints. This suffices in place
of any real differentiation theorem for the finite series. -/
theorem mesh (F : Rat → QReal) (hr : 0≤r) (hk : 0≤k)
    (e : ∀ a b, 0≤a → a≤b → b≤r → F b-F a ≤ ofRat (k*(b-a)^2)) :
    F r ≤ F 0 := by
  have aux (n : Nat) : 0<n → Local F r (k/(n:Rat)) := by
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn
      by_cases h : n=0
      · rw [h,show ((Nat.succ 0:Nat):Rat)=1 by decide +kernel, show k/1=k by grind]
        exact e
      apply refine_once (ih (by omega))
      have ha := rat_natCast_pos (show 0<n by omega)
      have hb := rat_natCast_pos hn
      rw [rat_div_le_iff ha]
      apply Rat.le_of_mul_le_mul_right _ hb
      rw [show 2*(k/((n.succ:Nat):Rat))*(n:Rat)*((n.succ:Nat):Rat)=
          2*(k/((n.succ:Nat):Rat)*((n.succ:Nat):Rat))*(n:Rat) by grind,
          rat_div_mul_cancel (Rat.ne_of_gt hb)]
      have hm : ((n.succ:Nat):Rat) ≤ 2*(n:Rat) := by
        have : (1:Rat) ≤ (n:Rat) := by exact_mod_cast (show 1≤n by omega)
        rw [Nat.succ_eq_add_one,Rat.natCast_add];grind
      have := Rat.mul_le_mul_of_nonneg_left hm hk;grind
  apply Classical.byContradiction
  intro h
  obtain ⟨q,hq,hq'⟩ := between (show 0<F r-F 0 by grind)
  obtain ⟨N,hN,hN'⟩ := rat_exists_div_lt (rat_mul_nonneg hk (rat_pow_nonneg hr 2))
    (positive_rat hq)
  have g := aux N hN 0 r (by decide) hr Rat.le_refl
  have hv : k/(N:Rat)*(r-0)^2=k*r^2/(N:Rat) := by
    simp only [Rat.div_def];grind
  rw [hv] at g
  exact hq' (le_trans g (ofRat_le_ofRat.mpr (Rat.le_of_lt hN')))

theorem mul_cancel {a b c : Rat} (hc : c≠0) (e : a*c=b*c) : a=b := by
  have := congrArg (fun x => x*c⁻¹) e
  simp only [Rat.mul_assoc,Rat.mul_inv_cancel _ hc,Rat.mul_one] at this
  exact this

theorem logstep (hx : 0<x) (hy : 0<y) :
    ofRat ((y-x)/y) ≤ ln y-ln x ∧ ln y-ln x ≤ ofRat ((y-x)/x) := by
  have l := ln_le_sub_one (rat_div_pos hx hy)
  have h := ln_le_sub_one (rat_div_pos hy hx)
  have e₀ : x/y-1= -((y-x)/y) := by
    apply mul_cancel (Rat.ne_of_gt hy)
    have := rat_div_mul_cancel (a:=x) (Rat.ne_of_gt hy)
    have := rat_div_mul_cancel (a:=y-x) (Rat.ne_of_gt hy)
    grind
  have e₁ : y/x-1= (y-x)/x := by
    apply mul_cancel (Rat.ne_of_gt hx)
    have := rat_div_mul_cancel (a:=y) (Rat.ne_of_gt hx)
    have := rat_div_mul_cancel (a:=y-x) (Rat.ne_of_gt hx)
    grind
  rw [ln_div hx hy,e₀,ofRat_neg] at l
  rw [ln_div hy hx,e₁] at h
  grind

end Series

end VariableTree.Analysis
