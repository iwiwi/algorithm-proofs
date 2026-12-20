module

public import Lift.LogSeries

/-! # Bounds used for the small-density complement term -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Series

open Scales

variable {x y r : Rat}

private theorem step (_hx : 0≤x) (he : x≤y) (hu : y≤1/2) :
    ofRat ((y-x)/(1-y)) ≤ ln (1-x)-ln (1-y)+ofRat (8*(y-x)^2) ∧
    ln (1-x)-ln (1-y) ≤ ofRat ((y-x)/(1-x))+ofRat (8*(y-x)^2) := by
  have h := logstep (by grind : 0<1-y) (by grind : 0<1-x)
  rw [show 1-x-(1-y)=y-x by grind] at h
  have h₁ := stable (by grind : 1/2≤1-y) (by grind : 1/2≤1-x)
    (by grind : 0≤y-x) (by grind)
  have h₂ := ofRat_le_ofRat.mpr h₁
  rw [ofRat_add] at h₂
  grind

private theorem minus (hx : 0≤x) (hr : x≤1/2) (n : Nat) :
    ofRat (poly 1 n x)≤ -ln (1-x) ∧ -ln (1-x)≤ofRat (major 1 n (1-x) x) := by
  have h₀ : ln (1-0)=0 := by rw [show (1:Rat)-0=1 by grind,ln_one]
  constructor
  · have h := mesh (fun a => ofRat (poly 1 n a)+ln (1-a)) hx (by decide : (0:Rat)≤8)
    simp only [poly_zero,embed_zero,h₀] at h
    suffices ofRat (poly 1 n x)+ln (1-x)≤0+0 by grind
    apply h
    intro a b ha hb hc
    have h₁ := (step ha hb (Rat.le_trans hc hr)).1
    have h₂ := below ha hb 1 n (by grind)
    have h₃ := ofRat_le_ofRat.mpr (show poly 1 n b-poly 1 n a≤(b-a)/(1-b) by
      rw [Rat.pow_one] at h₂;exact h₂)
    rw [ofRat_sub] at h₃
    grind
  · have h := mesh (fun a => -ln (1-a)-ofRat (major 1 n (1-x) a)) hx (by decide : (0:Rat)≤8)
    simp only [major_zero,embed_zero,h₀] at h
    suffices -ln (1-x)-ofRat (major 1 n (1-x) x)≤ -0-0 by grind
    apply h
    intro a b ha hb hc
    have h₁ := (step ha hb (Rat.le_trans hc hr)).2
    have h₂ := above ha hb 1 n (by grind : 0<1-x) (by grind)
    rw [Rat.pow_one] at h₂
    have h₃ := ofRat_le_ofRat.mpr h₂
    rw [ofRat_sub] at h₃
    grind

/-- 1 minus the sum of x^j/(j(j+1)) for 1≤j≤n. -/
def complement : Nat → Rat → Rat
  | 0, _ => 1
  | n+1, p => complement n p - term n p/((n+2:Nat):Rat)

private theorem next (x : Rat) (n : Nat) :
    x*(term n x - term n x/((n+2:Nat):Rat))=term (n+1) x := by
  have hb := rat_natCast_pos (Nat.succ_pos (n+1))
  have ha := rat_natCast_pos (Nat.succ_pos n)
  apply mul_cancel (Rat.ne_of_gt hb)
  have h₀ : term (n+1) x*((n+2:Nat):Rat) = x^(n+2) := rat_div_mul_cancel (Rat.ne_of_gt hb)
  have h₁ : term n x*((n+1:Nat):Rat) = x^(n+1) := rat_div_mul_cancel (Rat.ne_of_gt ha)
  have h₂ := rat_div_mul_cancel (a:=term n x) (Rat.ne_of_gt hb)
  have h₃ := congrArg (fun a => x*a) h₂
  have h₄ := congrArg (fun a => x*a) h₁
  have hc : ((n+2:Nat):Rat)=((n+1:Nat):Rat)+1 := by rw [Rat.natCast_add n 2,Rat.natCast_add];grind
  rw [h₀,Rat.pow_succ]
  simp only [Nat.succ_eq_add_one,Nat.add_assoc] at *
  grind

private theorem identity (n : Nat) (x : Rat) :
    (1-x)*poly 1 (n+1) x = x*(complement n x-term n x) := by
  induction n with
  | zero =>
    have h : term 0 x=x := by simp only [term];grind
    rw [poly,poly,Nat.mul_zero,complement,h];grind
  | succ n ih =>
    rw [poly,Nat.one_mul,complement]
    have := next x n
    grind



private theorem high (n : Nat) (hx : 0≤x) (hr : x≤1/2) :
    (1-x)*major 1 (n+1) (1-x) x ≤ x*complement n x := by
  rw [major,Nat.one_mul]
  have h₀ := identity n x
  have h₁ := next x n
  have h₂ := rat_mul_nonneg hx (rat_div_nonneg
    (show 0≤term n x from rat_div_nonneg (rat_pow_nonneg hx _) (rat_natCast_pos (Nat.succ_pos n)))
    (rat_natCast_pos (Nat.succ_pos (n+1))))
  have h₃ := rat_div_mul_cancel (a:=term (n+1) x) (by grind : 1-x≠0)
  grind

theorem bounds (hx : 0≤x) (hr : x≤1/2) (n : Nat) :
    ofRat (complement n x-term n x)≤bar x ∧ bar x≤ofRat (complement n x) := by
  by_cases hz : x=0
  · rw [hz,bar,ite_eq_left rfl,term_zero,show complement n 0=1 by
      induction n with
      | zero => rfl
      | succ n h => rw [complement,h,term_zero,Rat.div_def,Rat.zero_mul];grind]
    rw [show (1:Rat)-0=1 by grind,embed_one]
    exact ⟨le_refl _,le_refl _⟩
  have hp : 0<x := by grind
  have hq : 0<1-x := by grind
  obtain ⟨hl,hh⟩ := minus hx hr (n+1)
  have ht := bar_mul x
  rw [hRat,ite_eq_left hq,scale_eq,ofRat_neg] at ht
  have h₀ := mul_le_left hl (embed_nn (Rat.le_of_lt hq))
  have h₁ := mul_le_left hh (embed_nn (Rat.le_of_lt hq))
  have h₂ := congrArg ofRat (identity n x)
  have h₃ := ofRat_le_ofRat.mpr (high n hx hr)
  rw [embed_mul,embed_mul] at h₂ h₃
  exact ⟨cancel (by grind) (embed_pos hp),cancel (by grind) (embed_pos hp)⟩

theorem small42 (hx : 0≤x) (hr : x≤1/2) :
    ofRat (1-x/2-x^2/2)≤bar x ∧ bar x≤ofRat (1-x/2) := by
  have h := bounds hx hr 1
  have h₀ : complement 1 x=1-x/2 := by
    rw [complement,complement,show term 0 x=x by simp only [term];grind];rfl
  rw [h₀] at h
  exact h

theorem small55 (hx : 0≤x) (hr : x≤1/16) :
    ofRat (complement 14 x-1/36028797018963968)≤bar x ∧ bar x≤ofRat (complement 14 x) := by
  have h := bounds hx (by grind) 14
  have h₁ := rat_div_le_div_of_pos_right (rat_pow_le_pow hx hr 15) (by decide : (0:Rat)<15)
  have h₂ : term 14 x≤1/36028797018963968 :=
    Rat.le_trans h₁ (by decide +kernel)
  exact ⟨le_trans (ofRat_le_ofRat.mpr (by grind)) h.1,h.2⟩

end Series

end VariableTree.Analysis
