module

public import Lift.Divergence

/-! # Moving the split to the near endpoints of a rectangle -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace StepCost

variable {p t x y a b r v d : Rat}

/-- When drawn on the line, going from x to y passes first through a,
then b. The relative entropy term can only decrease by moving inward. -/
theorem inward (hx : 0≤x) (hy : 0<y) (ha : 0≤a) (hb : 0<b)
    (hn : x≤a ∧ a≤b ∧ b≤y ∨ y≤b ∧ b≤a ∧ a≤x) :
    rel a b ≤ rel x y := by
  by_cases hz : a=0
  · have he : x=0 ∧ b≤y := by grind
    rw [rel,rel,hz,he.1,embed_zero]
    have := ofRat_le_ofRat.mpr he.2
    grind
  have hap : 0<a := by grind
  have u := hRat_tangent hx hap
  rw [scale_eq,embed_one] at u
  have q := ln_le_sub_one (rat_div_pos hy hb)
  rw [ln_div hy hb,ofRat_sub,embed_one] at q
  have eq : y/b*b=y := rat_div_mul_cancel (Rat.ne_of_gt hb)
  have w : ofRat b*(ln y-ln b) ≤ ofRat y-ofRat b := by
    have h := mul_le_right q (embed_nn (Rat.le_of_lt hb))
    have := congrArg ofRat eq
    rw [embed_mul] at this
    grind
  have h₀ : ofRat x*(ln y-ln b) ≤ ofRat y-ofRat b := by
    rcases hn with ⟨_h₁,_h₂,h₃⟩|⟨h₁,_h₂,_h₃⟩
    · exact le_trans (mul_le_right (ofRat_le_ofRat.mpr (by grind : x≤b))
        (by have := ln_mono hb h₃; grind)) w
    · have h := mul_le_right (ofRat_le_ofRat.mpr (by grind : b≤x))
        (show 0 ≤ ln b-ln y by have := ln_mono hy h₁;grind)
      grind
  have h₁ : 0 ≤ (ofRat x-ofRat a)*(ln a-ln b) := by
    rcases hn with ⟨h₁,h₂,_⟩|⟨_,h₂,h₃⟩
    · have := ofRat_le_ofRat.mpr h₁
      have h := mul_nn (show 0 ≤ ofRat a-ofRat x by grind)
        (show 0 ≤ ln b-ln a by have := ln_mono hap h₂;grind)
      grind
    · have := ofRat_le_ofRat.mpr h₃
      exact mul_nn (by grind) (by have := ln_mono hb h₂;grind)
  rw [rel,rel,h_at ha]
  grind

/-- a is an endpoint of the p interval and b is the corresponding
endpoint of the t interval. neg indicates the side t+p≥1. -/
def Near (p t a b : Rat) (neg : Bool) : Prop :=
  0<a ∧ a≤1/2 ∧ 0≤b ∧ b≤1 ∧
  if neg then a≤p ∧ b≤t ∧ 1≤a+b
         else p≤a ∧ t≤b ∧ a+b≤1

theorem endpoints (hp : 0<p) (hp' : p≤1/2) (ht : 0≤t) (ht' : t≤1)
    {neg : Bool} (h : Near p t a b neg) :
    rel (1-b) a ≤ rel (1-t) p ∧ rel t (1-p) ≥ rel b (1-a) ∧
    rel (1-b) p ≤ rel (1-t) p := by
  obtain ⟨ha,ha',hb,hb',hn⟩ := h
  refine ⟨inward (by grind) hp (by grind) ha ?_,inward ht (by grind) hb (by grind) ?_,
    inward (by grind) hp (by grind) hp ?_⟩ <;> split at hn <;> grind

def delta (p t : Rat) (neg : Bool) := if neg then p+t-1 else 1-p-t

theorem delta_le {neg : Bool} (h : Near p t a b neg) :
    0≤delta a b neg ∧ delta a b neg≤delta p t neg := by
  obtain ⟨_,_,_,_,hn⟩ := h
  unfold delta
  cases neg <;> grind

theorem arg_scaled (hp' : p≤1/2) (t : Rat) (neg : Bool) :
    SmallRatio.signed (delta p t neg * p / ((1-p)*(1-p))) neg = argument p t := by
  have h : 0<1-p := by grind
  have he : delta p t neg * p / ((1-p)*(1-p))*((1-p)*(1-p)) = delta p t neg*p :=
    rat_div_mul_cancel (Rat.ne_of_gt (rat_mul_pos h h))
  have h₁ := argument_eq hp' t
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ (rat_mul_pos h h) <;>
    unfold SmallRatio.signed <;> cases neg <;> unfold delta at * <;> grind

end StepCost

end VariableTree.Analysis
