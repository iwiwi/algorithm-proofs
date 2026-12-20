module

public import Lift.Range

/-! # Checking a parent split throughout a rectangle -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep StepCost

variable {t r : Bool} {s : Box} {p d a b f i : Rat} {y k : QReal}

/-- Second option for the first divergence term. Endpoints on both
sides give a sign-independent test for the numerator. -/
structure Alt (g : Frame t s) (b f : Rat) : Prop where
  nn : 0≤f
  down : ofRat f*(ln 2+ofRat g.yh*bar g.pl) ≤
    ofRat (1-b)*ln 2+ofRat g.yl*(-hRat (1-b)-ofRat (1-b)+ofRat g.pl)
  up : ofRat f*(ln 2+ofRat g.yh*bar g.pl) ≤
    ofRat (1-b)*ln 2+ofRat g.yh*(-hRat (1-b)-ofRat (1-b)+ofRat g.pl)

theorem Alt.read {g : Frame t s} (e : InBox t r s p d) (c : Coordinate p y k)
    (v : Alt g b f) :
    Alternative p b g.pl y (ln 2+ofRat g.yh*bar g.pl) (ofRat f) := by
  obtain ⟨hl,hh⟩ := g.chart e c
  have h₀ := e.positive
  have h₁ := e.half
  refine ⟨c.yp,c.first,?_,embed_nn v.nn,interval hl hh _ _ _ v.down v.up⟩
  have hb := bar_mono g.low (g.bounds e).1 h₁
  have hu := mul_le_left hb (show 0≤y by have := c.yp;grind)
  have ht := mul_le_right hh (bar_nn g.low (by have := (g.bounds e).1;grind))
  have hf := c.first
  have h₂ := mul_le_left (show y*(bar p-ln p)≤ln 2+ofRat g.yh*bar g.pl by grind)
    (embed_nn (Rat.le_of_lt h₀))
  rw [H_eq h₀];grind

theorem Frame.split (_g : Frame t s) (e : InBox t r s p d) :
    s.lo ≤ d/p ∧ d/p ≤ s.hi := by
  have h := e.positive
  exact ⟨(rat_le_div_iff h).mpr (by have := e.bottom;grind),
    (rat_div_le_iff h).mpr (by have := e.top;grind)⟩

theorem Frame.pieces (g : Frame t s) (e : InBox t r s p d) (c : Coordinate p y k) :
    ofRat g.kl*HRat p ≤ ofRat p ∧ ofRat p ≤ ofRat g.kh*HRat p := by
  obtain ⟨hl,hh⟩ := g.ratio e c
  have hn : 0≤HRat p := by have := Hpos e.positive e.half;grind
  rw [← c.second]
  exact ⟨mul_le_right hl hn,mul_le_right hh hn⟩

inductive Gain (g : Frame t s) (i : Rat) : Prop
  | zero (bound : i≤0)
  | parts {a b u f w m z : Rat} {neg : Bool}
      (corner : Near (if neg then g.pl else g.ph) (if neg then s.lo else s.hi) a b neg)
      (first : ofRat f ≤ ofRat g.kl*rel (1-b) a ∨ Alt g b f)
      (second : ofRat m ≤ ofRat g.kl*rel b (1-a))
      (size : u*((1-g.pl)*(1-g.pl)) ≤ delta a b neg*g.pl)
      (ratio : Ratio u neg (ofRat z))
      (last : w ≤ g.kl*(delta a b neg*z))
      (sum : 2*i ≤ f+2*m+w)

theorem Gain.read {g : Frame t s} (a : Gain g i) (e : InBox t r s p d) (c : Coordinate p y k) :
    Estimate p (d/p) (ofRat i) := by
  cases a with
  | zero hi => exact .zero (by have := ofRat_le_ofRat.mpr hi;rw [embed_zero] at this;exact this)
  | @parts a b u f w m z neg corner h₁ h₂ size ratio last sum =>
    have hn : Near p (d/p) a b neg := by
      have := g.bounds e
      have := g.split e
      unfold Near at *
      cases neg <;> simp only [Bool.false_eq_true,ite_true,ite_false] at * <;> grind
    refine .terms (f:=ofRat f) (w:=ofRat w) hn g.low (g.bounds e).1 (g.pieces e c).1 ?_ h₂ size ratio ?_ ?_
    · rcases h₁ with h|h
      · exact .inl h
      exact .inr ⟨_,_,h.read e c⟩
    · simpa only [embed_mul] using ofRat_le_ofRat.mpr last
    · simpa only [embed_mul,embed_two,ofRat_add] using ofRat_le_ofRat.mpr sum

end Boxes

end VariableTree.Analysis
