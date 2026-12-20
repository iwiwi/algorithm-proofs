module

public import Lift.KnotMix

/-! # The optional fee for small child densities -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep Strip StepCost

variable {t r i : Bool} {s : Box} {p d q u z W B C : Rat} {b : Band}
    {A : Data} {h : History} {w y k y' k' : QReal} {g : Frame t s}

theorem child_cap (e : InBox t r s p d) (i : Bool) : light (child i p d)≤p*2 := by
  have := e.nonnegative
  have := e.cap
  unfold light child
  split <;> split <;> grind

theorem small (e : InBox t r s p d) (c : Coordinate p y k)
    (hl : 0<q) (hu : q≤p*2) (hq : q≤1/2) (c' : Coordinate q y' k')
    (hz : g.yh<1) (ha : ofRat g.yh ≤ ofRat z*((1-ofRat g.yh)*ln 2)) :
    k'≤ofRat z := by
  have hp := e.positive
  have hk := c'.kp
  have h₀ := (g.chart e c).2
  have h₁ := mul_le_right h₀ (show 0≤ -ln p by
    have := Sweep.density hp e.half;have := ell;grind)
  have h₂ := ln_mono hl hu
  rw [ln_mul hp (by decide)] at h₂
  have h₃ := mul_le_left h₂ (embed_nn g.y₁)
  have h₄ := c.first
  have h₅ := mul_nn (embed_nn g.y₁) (bar_nn (Rat.le_of_lt hl) (by grind : q≤1))
  have h₆ := mul_le_left
    (show (1-ofRat g.yh)*ln 2 ≤ ofRat g.yh*(bar q-ln q) by grind)
    (show 0≤k' by grind)
  have h₇ := congrArg (fun t => ofRat g.yh*t) (c'.entropy hl)
  have ht := embed_pos (show 0<1-g.yh by grind)
  rw [ofRat_sub,embed_one] at ht
  exact cancel (by grind) (prod_pos ht ell)

def sumK (x : Key) (A : Data) := x.k A true + x.k A false

def surcharge (x : Key) (A : Data) :=
  ln 2*ofRat (x.splitPrice A) + ofRat (1/2)*ofRat (sumK x A)

theorem surcharge_nn (x : Key) (A : Data) : 0≤surcharge x A := by
  have h₁ := mul_nn (ln_nonneg (by decide : (1:Rat)≤2)) (embed_nn (A.gpos x.split))
  have h₂ : 0≤sumK x A := by
    change 0≤A.right x.row+A.left x.row
    have := A.rpos x.row;have := A.lpos x.row;grind
  have := mul_nn (embed_nn (by decide +kernel : (0:Rat)≤1/2)) (embed_nn h₂)
  unfold surcharge Key.splitPrice
  grind

def premium (Y : Plane) := ln 2*Y.g + ofRat (1/2)*(Y.l+Y.r)

theorem Key.charge (x : Key) (A : Data) (h : History) (f : Bool) (q : Rat) :
    premium (x.plane A h f q) = surcharge x A := by
  rw [premium,surcharge,(x.price A h f q).2.1,sumK,ofRat_add]
  cases f <;> simp only [Key.plane,swap,Sheet.row,turn,Key.k,Bool.false_eq_true,ite_true,ite_false,
    Strip.flip,Data.sheet,Key.splitPrice] <;> grind

theorem charge_blend (Y Z : Plane) (f : QReal) :
    premium (Y.blend Z f) = f*premium Y+(1-f)*premium Z := by
  simp only [premium,Plane.blend];grind

theorem pay {w : Units} {Y : Plane}
    (hl : 0<q) (hq : q≤1/2) (c : Coordinate q y k) :
    w.P q*(k*premium Y) = w.D q*ofRat q*premium Y := by
  have h₁ := w.eq q (Rat.le_of_lt hl) hq
  have h₂ := c.second
  rw [← h₁,← h₂]
  grind

end Boxes

end VariableTree.Analysis
