module

public import Lift.PowersStep

/-! # Geometric series bounds on rational logarithms -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Series

variable {x y r u v a b : Rat}

theorem stable (hx : 1/2≤x) (hy : 1/2≤y)
    (ha : 0≤a) (hb : y≤x+2*a) : a/x ≤ a/y+8*a^2 := by
  have hx' : 0<x := by grind
  have hy' : 0<y := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_left hy (Rat.le_of_lt hx')
  have h₂ := Rat.mul_le_mul_of_nonneg_left hb ha
  have h₃ := Rat.mul_le_mul_of_nonneg_right (show 1≤4*x*y by grind) (rat_pow_nonneg ha 2)
  have h₄ := rat_div_mul_cancel (a:=a) (Rat.ne_of_gt hy')
  rw [rat_div_le_iff hx']
  apply Rat.le_of_mul_le_mul_right _ hy'
  have := congrArg (fun z => z*x) h₄
  grind

private theorem square (hx : 0≤x) (hr : x≤1/3) : 8/9≤1-x^2 := by
  have := rat_pow_le_pow hx hr 2
  grind

def pair (x : Rat) := ln (1+x)-ln (1-x)

private theorem both (hx : 0≤x) (he : x≤y) (hr : y≤1/3) :
    ofRat (2*((y-x)/(1-y^2))) ≤ pair y-pair x+ofRat (16*(y-x)^2) ∧
    pair y-pair x ≤ ofRat (2*((y-x)/(1-x^2)))+ofRat (16*(y-x)^2) := by
  have hy : 0≤y := by grind
  let u := (1+y)*(1-x)
  let v := (1-y)*(1+x)
  have hu : 1/2≤u := by
    have := rat_mul_nonneg hy (show 0≤1-x by grind)
    unfold u;grind
  have hv : 1/2≤v := by
    have := rat_mul_nonneg hx (show 0≤1-y by grind)
    unfold v;grind
  obtain ⟨h₀,h₁⟩ := logstep (show 0<v by grind) (show 0<u by grind)
  have eq : ln u-ln v=pair y-pair x := by
    unfold u v pair
    rw [ln_mul (by grind) (by grind),ln_mul (by grind) (by grind)]
    grind
  have h₂ := square hx (by grind)
  have h₃ := square hy hr
  have h₄ := rat_mul_nonneg (show 0≤y-x by grind) (show 0≤1-y by grind)
  have h₅ := rat_mul_nonneg (show 0≤y-x by grind) (show 0≤1-x by grind)
  have ha := stable (show 1/2≤1-y^2 by grind) hu (show 0≤y-x by grind) (by unfold u;grind)
  have hb := stable hv (show 1/2≤1-x^2 by grind) (show 0≤y-x by grind) (by unfold v;grind)
  have h₆ : 2*((y-x)/(1-y^2)) ≤ (u-v)/u+16*(y-x)^2 := by
    rw [show u-v=(y-x)+(y-x) by unfold u v;grind, ← rat_div_add_div]
    grind
  have h₇ : (u-v)/v ≤ 2*((y-x)/(1-x^2))+16*(y-x)^2 := by
    rw [show u-v=(y-x)+(y-x) by unfold u v;grind, ← rat_div_add_div]
    grind
  have h₈ := ofRat_le_ofRat.mpr h₆
  have h₉ := ofRat_le_ofRat.mpr h₇
  rw [ofRat_add] at h₈ h₉
  grind

theorem odd (hx : 0≤x) (hr : x≤1/3) (n : Nat) :
    ofRat (2*poly 2 n x)≤pair x ∧ pair x≤ofRat (2*major 2 n (8/9) x) := by
  have h₀ : pair 0=0 := by
    unfold pair
    rw [Rat.add_zero,show (1:Rat)-0=1 by grind];grind
  constructor
  · have h := mesh (fun a => ofRat (2*poly 2 n a)-pair a) hx (by decide : (0:Rat)≤16)
    simp only [poly_zero,Rat.mul_zero,embed_zero,h₀] at h
    suffices ofRat (2*poly 2 n x)-pair x≤0-0 by grind
    apply h
    intro a b ha hb hc
    have he := square (Rat.le_trans ha hb) (Rat.le_trans hc hr)
    have h₁ := (both ha hb (Rat.le_trans hc hr)).1
    have h₂ := below ha hb 2 n (by grind)
    have h₃ := ofRat_le_ofRat.mpr (show 2*poly 2 n b-2*poly 2 n a≤2*((b-a)/(1-b^2)) by grind)
    rw [ofRat_sub] at h₃
    grind
  · have h := mesh (fun a => pair a-ofRat (2*major 2 n (8/9) a)) hx (by decide : (0:Rat)≤16)
    simp only [major_zero,Rat.mul_zero,embed_zero,h₀] at h
    suffices pair x-ofRat (2*major 2 n (8/9) x)≤0-0 by grind
    apply h
    intro a b ha hb hc
    have h₁ := (both ha hb (Rat.le_trans hc hr)).2
    have h₂ := above ha hb 2 n (by decide +kernel : (0:Rat)<8/9) (square ha (by grind))
    have h₃ := ofRat_le_ofRat.mpr (show 2*((b-a)/(1-a^2))≤
      2*major 2 n (8/9) b-2*major 2 n (8/9) a by grind)
    rw [ofRat_sub] at h₃
    grind



private theorem pair_mass (hx : 1≤x) (hh : x≤2) :
    let z := (x-1)/(x+1)
    0≤z ∧ z≤1/3 ∧ pair z=ln x := by
  have hp : 0<x+1 := by grind
  let z := (x-1)/(x+1)
  have h₀ : 0≤z := rat_div_nonneg (by grind) hp
  have h₁ : z≤1/3 := (rat_div_le_iff hp).mpr (by grind)
  have h₂ : z*(x+1)=x-1 := rat_div_mul_cancel (Rat.ne_of_gt hp)
  have h₃ : 1+z=x*(1-z) := by grind
  refine ⟨h₀,h₁,?_⟩
  change ln (1+z)-ln (1-z)=ln x
  rw [h₃,ln_mul (by grind) (by grind)]
  grind

def logFloor (n : Nat) (x : Rat) := 2*poly 2 n ((x-1)/(x+1))

def logTail (n : Nat) := 2*(term (2*n) (1/3)/(8/9))

theorem core (hx : 1≤x) (hh : x≤2) (n : Nat) :
    ofRat (logFloor n x)≤ln x ∧ ln x≤ofRat (logFloor n x+logTail n) := by
  obtain ⟨ha,hb,hc⟩ := pair_mass hx hh
  have h := odd ha hb n
  rw [hc] at h
  refine ⟨h.1,le_trans h.2 (ofRat_le_ofRat.mpr ?_)⟩
  have hd := rat_div_le_div_of_pos_right (rat_pow_le_pow ha hb (2*n+1))
    (rat_natCast_pos (Nat.succ_pos (2*n)))
  have := rat_div_le_div_of_pos_right hd (by decide +kernel : (0:Rat)<8/9)
  unfold logFloor logTail major term;grind

theorem log42 (hx : 1≤x) (hh : x≤2) :
    ofRat (logFloor 15 x)≤ln x ∧ ln x≤ofRat (logFloor 15 x+1/4398046511104) := by
  have h := core hx hh 15
  have := show logTail 15 ≤ 1/4398046511104 by decide +kernel
  exact ⟨h.1,le_trans h.2 (ofRat_le_ofRat.mpr (by grind))⟩

theorem log55 (hx : 1≤x) (hh : x≤2) :
    ofRat (logFloor 20 x)≤ln x ∧ ln x≤ofRat (logFloor 20 x+1/36028797018963968) := by
  have h := core hx hh 20
  have := show logTail 20 ≤ 1/36028797018963968 by decide +kernel
  exact ⟨h.1,le_trans h.2 (ofRat_le_ofRat.mpr (by grind))⟩

end Series

end VariableTree.Analysis
