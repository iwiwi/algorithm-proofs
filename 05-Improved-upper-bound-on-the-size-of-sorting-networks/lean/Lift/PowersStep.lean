module

public import Lift.Mesh

/-! # Monomial increments and finite polynomial sums -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Series

variable {x y : Rat}

theorem powers (hx : 0≤x) (he : x≤y) (n : Nat) :
    ((n+1:Nat):Rat)*x^n*(y-x) ≤ y^(n+1)-x^(n+1) ∧
    y^(n+1)-x^(n+1) ≤ ((n+1:Nat):Rat)*y^n*(y-x) := by
  induction n with
  | zero => simp only [Rat.pow_zero];grind
  | succ n ih =>
    have hl := Rat.mul_le_mul_of_nonneg_left ih.1 hx
    have hu := Rat.mul_le_mul_of_nonneg_left ih.2 (Rat.le_trans hx he)
    have hv := Rat.mul_le_mul_of_nonneg_right (rat_pow_le_pow hx he (n+1))
      (show 0≤y-x by grind)
    simp only [Rat.pow_succ,Rat.natCast_add] at hl hu hv ⊢
    grind

/-- T n contributes the monomial of degree n+1. -/
def term (n : Nat) (x : Rat) := x^(n+1)/((n+1:Nat):Rat)

theorem term_zero (n : Nat) : term n 0=0 := by
  unfold term;rw [Rat.pow_succ,Rat.mul_zero,Rat.div_def,Rat.zero_mul]

theorem monomial (hx : 0≤x) (he : x≤y) (n : Nat) :
    x^n*(y-x) ≤ term n y-term n x ∧ term n y-term n x ≤ y^n*(y-x) := by
  obtain ⟨l,h⟩ := powers hx he n
  have hp := rat_natCast_pos (Nat.succ_pos n)
  unfold term
  rw [rat_div_sub_div,rat_div_le_iff hp,rat_le_div_iff hp]
  grind

/-- Sums of terms indexed by a power sequence, starting with
degree one and increasing the degree by d. -/
def poly (d : Nat) : Nat → Rat → Rat
  | 0, _ => 0
  | n+1, a => poly d n a + term (d*n) a

def geom (d : Nat) : Nat → Rat → Rat
  | 0, _ => 0
  | n+1, a => geom d n a + a^(d*n)

theorem poly_zero (d n : Nat) : poly d n 0=0 := by
  induction n with
  | zero => rfl
  | succ n h => rw [poly,h,term_zero,Rat.zero_add]

theorem sum_pow (x : Rat) (m n : Nat) : x^(m+n)=x^m*x^n := by
  induction n with
  | zero => rw [Nat.add_zero,Rat.pow_zero,Rat.mul_one]
  | succ n h => rw [Nat.add_succ,Rat.pow_succ,h,Rat.pow_succ,Rat.mul_assoc]

theorem geom_eq (d n : Nat) (x : Rat) :
    geom d n x*(1-x^d)=1-x^(d*n) := by
  induction n with
  | zero => simp only [geom,Nat.mul_zero,Rat.pow_zero];grind
  | succ n h => rw [geom,Nat.mul_succ,sum_pow];grind

theorem increments (hx : 0≤x) (he : x≤y) (d n : Nat) :
    geom d n x*(y-x) ≤ poly d n y-poly d n x ∧
    poly d n y-poly d n x ≤ geom d n y*(y-x) := by
  induction n with
  | zero => simp only [geom,poly];grind
  | succ n h =>
    have := monomial hx he (d*n)
    simp only [geom,poly]
    grind

theorem below (hx : 0≤x) (he : x≤y) (d n : Nat) (hp : 0<1-y^d) :
    poly d n y-poly d n x ≤ (y-x)/(1-y^d) := by
  apply Rat.le_trans (increments hx he d n).2
  rw [rat_le_div_iff hp]
  have h₀ := geom_eq d n y
  have h₁ := congrArg (fun a => a*(y-x)) h₀
  have h₂ := rat_mul_nonneg (rat_pow_nonneg (Rat.le_trans hx he) (d*n)) (show 0≤y-x by grind)
  grind

/-- Include a terminal term divided by a uniform lower bound g
on 1-x^d. Its increment pays for the omitted geometric tail. -/
def major (d n : Nat) (g x : Rat) := poly d n x + term (d*n) x/g

theorem major_zero (d n : Nat) (g : Rat) : major d n g 0=0 := by
  rw [major,poly_zero,term_zero,Rat.div_def,Rat.zero_mul,Rat.zero_add]

theorem above {g : Rat} (hx : 0≤x) (he : x≤y) (d n : Nat)
    (hg : 0<g) (hp : g≤1-x^d) :
    (y-x)/(1-x^d) ≤ major d n g y-major d n g x := by
  have h₀ := (increments hx he d n).1
  have h₁ := (monomial hx he (d*n)).1
  have h₂ := rat_mul_nonneg (rat_pow_nonneg hx (d*n)) (show 0≤y-x by grind)
  have h₃ := rat_div_le_div_of_nonneg_left h₂ hg hp
  have h₄ := rat_div_le_div_of_pos_right h₁ hg
  have h₅ : 0<1-x^d := by grind
  have h₆ := congrArg (fun a => a*(y-x)) (geom_eq d n x)
  have ht : (y-x)/(1-x^d)=geom d n x*(y-x)+x^(d*n)*(y-x)/(1-x^d) := by
    apply mul_cancel (Rat.ne_of_gt h₅)
    have := rat_div_mul_cancel (a:=y-x) (Rat.ne_of_gt h₅)
    have := rat_div_mul_cancel (a:=x^(d*n)*(y-x)) (Rat.ne_of_gt h₅)
    grind
  rw [← rat_div_sub_div] at h₄
  rw [ht,major,major];grind

end Series

end VariableTree.Analysis
