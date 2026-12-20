module

public import Lift.Decisions

/-! # Closed boxes for density and split -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Sweep

/-- The horizontal coordinate is either -log₂ p or its reciprocal.
Use cross multiplication to include arbitrarily small rational p. -/
def num (tail : Bool) (p : Rat) := if tail then ln 2 else -ln p
def den (tail : Bool) (p : Rat) := if tail then -ln p else ln 2

structure Box where
  a : Rat
  b : Rat
  lo : Rat
  hi : Rat

def slab (a b : Rat) : Box := ⟨a,b,0,1⟩

structure InBox (tail fold : Bool) (s : Box) (p d : Rat) : Prop where
  positive : 0<p
  half : p≤1/2
  nonnegative : 0≤d
  cap : d≤p
  left : ofRat s.a*den tail p≤num tail p
  right : num tail p≤ofRat s.b*den tail p
  bottom : p*s.lo≤d
  top : d≤p*s.hi
  side : if fold then 1/2≤p+d else p+d≤1/2
  -- Only the tail at x ≥ 65 is used. Its last box is rounded outward.
  chart : tail=true → ofRat 65*ln 2≤ -ln p

/-- A rectangle may be discarded on the basis of strict separation
of an enclosing product from the fold. -/
inductive Exclude (tail : Bool) (s : Box) : Bool → Prop
  | high {q : Rat} (bound : ∀ p d, InBox tail true s p d → p≤q)
      (nn : 0≤1+s.hi) (skip : q*(1+s.hi)<1/2) : Exclude tail s true
  | low {q : Rat} (bound : ∀ p d, InBox tail false s p d → q≤p)
      (nn : 0≤1+s.lo) (skip : 1/2<q*(1+s.lo)) : Exclude tail s false

variable {t r : Bool} {s : Box} {p d : Rat}

theorem Exclude.impossible (e : Exclude t s r) (i : InBox t r s p d) : False := by
  have hs := i.side
  cases e with
  | high bound nn skip =>
    have := Rat.mul_le_mul_of_nonneg_right (bound _ _ i) nn
    have := i.top
    simp only [ite_true] at hs
    grind
  | low bound nn skip =>
    have := Rat.mul_le_mul_of_nonneg_right (bound _ _ i) nn
    have := i.bottom
    simp only [Bool.false_eq_true,ite_false] at hs
    grind

theorem InBox.xsplit (i : InBox t r s p d) (m : Rat) :
    InBox t r {s with b:=m} p d ∨ InBox t r {s with a:=m} p d := by
  rcases total (num t p) (ofRat m*den t p) with h|h
  · exact .inl {i with right:=h}
  · exact .inr {i with left:=h}

theorem InBox.tsplit (i : InBox t r s p d) (m : Rat) :
    InBox t r {s with hi:=m} p d ∨ InBox t r {s with lo:=m} p d := by
  rcases Rat.le_total (a:=d) (b:=p*m) with h|h
  · exact .inl {i with top:=h}
  · exact .inr {i with bottom:=h}

theorem density (hp : 0<p) (hp' : p≤1/2) : ln 2≤ -ln p := by
  have h := ln_mono hp hp'
  rw [show (1:Rat)/2= (2:Rat)⁻¹ by decide +kernel,ln_inv (by decide)] at h
  grind

theorem reservoir {z : Rat} (hz : 1≤65*z) (hp : 0<p) (hp' : p≤1/2)
    (tail : ofRat 65*ln 2≤ -ln p) :
    ofRat 0*den true p≤num true p ∧ num true p≤ofRat z*den true p := by
  have h₀ := ln_nonneg (show (1:Rat)≤2 by decide)
  have h₁ := mul_le_left tail (embed_nn (show 0≤z by grind))
  have h₂ := mul_le_right (ofRat_le_ofRat.mpr hz) h₀
  rw [embed_one,embed_mul] at h₂
  simp only [num,den,ite_true,embed_zero]
  have := density hp hp'
  grind

end Sweep

end VariableTree.Analysis
