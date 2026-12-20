module

public import Lift.RatioRound
public import Lift.GridBound

/-! # The three relative entropy terms in a split -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace StepCost

open SmallRatio

variable {p t x y a b r : Rat}

/-- Relative entropy with the two linear terms, extended at x=0. -/
def rel (x y : Rat) : QReal :=
  -hRat x - ofRat x*(ln y+1)+ofRat y

theorem rel_nn (hx : 0≤x) (hy : 0<y) : 0≤rel x y := by
  have h := hRat_tangent hx hy
  rw [scale_eq,embed_one] at h
  unfold rel
  grind

theorem h_at (hx : 0≤x) : hRat x= -ofRat x*ln x := by
  by_cases he : x=0
  · rw [he,hRat_zero,embed_zero]; grind
  rw [hRat,ite_eq_left (show 0<x by grind),scale_eq,ofRat_neg]

private theorem scale_h (ha : 0<a) (hx : 0≤x) :
    hRat (a*x) = ofRat a*hRat x-ofRat (a*x)*ln a := by
  by_cases he : x=0
  · rw [he,show a*0=0 by grind,hRat_zero,embed_zero];grind
  have hp : 0<x := by grind
  rw [h_at (Rat.le_of_lt (rat_mul_pos ha hp)), h_at hx,embed_mul,ln_mul ha hp]
  grind

theorem scale_rel (ha : 0<a) (hx : 0≤x) (hy : 0<y) :
    rel (a*x) (a*y) = ofRat a*rel x y := by
  unfold rel
  rw [scale_h ha hx,ln_mul ha hy,embed_mul,embed_mul]
  grind

theorem to_phi (ha : 0<a) (hr : -1≤r) :
    rel (a*(1+r)) a=ofRat a*divergence r := by
  have h := scale_rel ha (show 0≤1+r by grind) (show (0:Rat)<1 by decide)
  rw [show a*1=a by grind] at h
  rw [h,rel,divergence,h_at (show 0≤1+r by grind),ln_one,embed_one,ofRat_add,embed_one]
  grind

private theorem half (x : QReal) : 2*(ofRat (1/2)*x)=x := by
  rw [← times_assoc,← embed_two,← embed_mul,show (2:Rat)*(1/2)=1 by decide +kernel,
    embed_one];grind

/-- The joint distribution has four entries. The two mixed ones are equal. -/
theorem joint (hp : 0<p) (hq : p<1) (b : Rat) :
    2*IRat p b =
      rel (p-b) (p*p) + 2*rel b (p*(1-p)) + rel (1-(p+b)) ((1-p)*(1-p)) := by
  have hq' : 0<1-p := by grind
  have hj := half (JRat p b)
  rw [IRat, scale_eq, show 2*(HRat p - ofRat (1/2)*JRat p b)=
       2*HRat p - JRat p b by grind]
  rw [JRat,HRat,h_at (Rat.le_of_lt hp),h_at (Rat.le_of_lt hq'),scale_eq,embed_two]
  simp only [rel,ln_mul hp hp,ln_mul hp hq',ln_mul hq' hq',embed_mul,ofRat_add,ofRat_sub,embed_one]
  grind

def argument (p t : Rat) := p*(1-t-p)/((1-p)*(1-p))

theorem argument_eq (hp' : p≤1/2) (t : Rat) :
    argument p t*((1-p)*(1-p))=p*(1-t-p) := by
  have h : 0<1-p := by grind
  exact rat_div_mul_cancel (Rat.ne_of_gt (rat_mul_pos h h))

theorem argument_range (hp : 0<p) (hp' : p≤1/2) (ht : 0≤t) (ht' : t≤1) :
    -1≤argument p t ∧ argument p t≤1 := by
  have h : 0<1-p := by grind
  have h₁ := argument_eq hp' t
  have h₂ := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_of_lt hp)
  have h₃ := Rat.mul_le_mul_of_nonneg_left ht' (Rat.le_of_lt hp)
  have h₄ := Rat.mul_le_mul_of_nonneg_right (show p≤1-p by grind) (Rat.le_of_lt h)
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (rat_mul_pos h h) <;> grind

/-- The identity used by both interval checks, in product form.
No division by v or by a vanishing cell probability is required. -/
theorem decomposition (hp : 0<p) (hp' : p≤1/2) (ht : 0≤t) (ht' : t≤1) :
    2*IRat p (p*t) =
    ofRat p*rel (1-t) p + 2*ofRat p*rel t (1-p) +
      ofRat ((1-p)*(1-p))*divergence (argument p t) := by
  have h : 0<1-p := by grind
  have e := argument_eq hp' t
  have he : 1-(p+p*t) = ((1-p)*(1-p))*(1+argument p t) := by grind
  rw [joint hp (by grind),show p-p*t=p*(1-t) by grind,
    scale_rel hp (by grind) hp,scale_rel hp ht h,he,
    to_phi (rat_mul_pos h h) (argument_range hp hp' ht ht').1]
  grind

end StepCost

end VariableTree.Analysis
