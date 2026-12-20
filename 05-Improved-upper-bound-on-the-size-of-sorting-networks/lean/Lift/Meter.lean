module

public import Lift.ParentEnds

/-! # Testing the parent charge with finite data -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep StepCost

variable {t r : Bool} {s : Box} {p d b z : Rat} {y k : QReal}

/-- Use product comparisons to handle p₋=0. -/
theorem Range.leftRate (a : Range t s) (e : InBox t r s p d) (hz : 0≤z)
    (u : z*(1-a.pl)≤a.pl*s.lo) : z≤d/(1-p) := by
  have hl := (a.bounds e).1
  have h₁ := Rat.mul_le_mul_of_nonneg_left (show 1-p≤1-a.pl by grind) hz
  have h₂ := Rat.mul_le_mul_of_nonneg_right hl a.t₀
  have h₃ := e.bottom
  exact (rat_le_div_iff (by have := e.half;grind : 0<1-p)).mpr (by grind)

structure Meter (g : Frame t s) (x : Test b) where
  z₀ : Rat
  z₁ : Rat
  positive : 0≤z₀
  left : z₀*(1-g.pl)≤g.pl*s.lo
  right : z₁≤s.lo
  split : ofRat x.a≤ofRat (s.lo*g.kl)*ln 2
  price : Gain g x.i
  charge : s.hi*g.kh*(2-z₀-z₁)≤128*(x.fee-1+x.i+x.a)

variable {x : Test b} {g : Frame t s}

theorem Frame.low_price (m : Meter g x) (e : InBox t r s p d) (c : Coordinate p y k) :
    ofRat x.a*HRat p≤ofRat d*ln 2 := by
  have hn : 0≤HRat p := by have := Hpos e.positive e.half;grind
  have h₀ := mul_le_right m.split hn
  rw [embed_mul] at h₀
  have h₁ := mul_le_left (g.pieces e c).1 (embed_nn g.t₀)
  have h₂ := ofRat_le_ofRat.mpr e.bottom
  rw [embed_mul] at h₂
  have h₃ := mul_le_right (show ofRat s.lo*(ofRat g.kl*HRat p)≤ofRat d by grind)
    (ln_nonneg (by decide : (1:Rat)≤2))
  grind

theorem Frame.high_price (e : InBox t r s p d) (c : Coordinate p y k) (a : Frame t s) :
    ofRat d≤ofRat (s.hi*a.kh)*HRat p := by
  have ht : 0≤s.hi := by
    have := a.split e
    have := a.t₀
    grind
  have h₁ := mul_le_left (a.pieces e c).2 (embed_nn ht)
  have h₂ := ofRat_le_ofRat.mpr e.top
  rw [embed_mul] at h₂ ⊢
  grind

def Meter.read (m : Meter g x) (e : InBox t r s p d) (c : Coordinate p y k) :
    Parent p d (ofRat x.a) (ofRat x.i) (ofRat x.fee) :=
  ⟨m.z₀,m.z₁,ofRat (s.hi*g.kh),g.leftRate e m.positive m.left,
    Rat.le_trans m.right (g.split e).1,m.price.read e c,Frame.low_price m e c,
    g.high_price e c,by
      have h := ofRat_le_ofRat.mpr m.charge
      rw [embed_mul,embed_mul 128,ofRat_add,ofRat_add,ofRat_sub x.fee,embed_one] at h
      exact h⟩

end Boxes

end VariableTree.Analysis
