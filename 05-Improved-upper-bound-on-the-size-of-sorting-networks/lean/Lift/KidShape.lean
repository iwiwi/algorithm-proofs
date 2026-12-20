module

public import Lift.Meter

/-! # Folded and unfolded child densities -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep Strip StepCost

def child (right : Bool) (p d : Rat) := if right then p+d else p-d
def rate (right : Bool) (p d : Rat) := if right then d/p else d/(1-p)
def raw (right : Bool) (p d : Rat) := if right then 1+d/p else 1-d/p
def vmin (right : Bool) (s : Box) := if right then 1+s.lo else 1-s.hi
def vmax (right : Bool) (s : Box) := if right then 1+s.hi else 1-s.lo
def fold (right r : Bool) := right && r

variable {t r : Bool} {s : Box} {p d : Rat}

theorem child_raw (e : InBox t r s p d) (i : Bool) :
    child i p d=p*raw i p d := by
  have := rat_div_mul_cancel (a:=d) (Rat.ne_of_gt e.positive)
  unfold child raw
  cases i <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> grind

theorem child_range (e : InBox t r s p d) (i : Bool) :
    0≤child i p d ∧ child i p d≤1 := by
  have := e.half
  have := e.nonnegative
  have := e.cap
  unfold child;split <;> grind

theorem orientation (e : InBox t r s p d) (i : Bool) :
    if fold i r then 1/2≤child i p d else child i p d≤1/2 := by
  have := e.half
  have := e.nonnegative
  have := e.side
  cases r <;> cases i <;> simp only [fold,child,Bool.false_eq_true,ite_true,ite_false,
    Bool.true_and,Bool.false_and] at * <;> grind

theorem Xlight (x : Rat) : X (light x) = X x := by
  unfold X light
  split <;> grind

theorem raw_bounds (g : Frame t s) (e : InBox t r s p d) (i : Bool) :
    vmin i s≤raw i p d ∧ raw i p d≤vmax i s := by
  have := g.split e
  cases i <;> simp only [vmin,vmax,raw,Bool.false_eq_true,ite_true,ite_false] <;> grind

structure Span (g : Frame t s) (i : Bool) where
  l : Rat
  h : Rat
  lo : 0≤l
  low : l≤vmin i s
  rev : g.ph*(l+vmax i s)≤1
  high : vmax i s≤h ∨ 1≤g.pl*(h+vmin i s)
  hi : h≤2
  nn : 0≤h

variable {g : Frame t s} {i : Bool}

theorem Span.bounds (w : Span g i) (e : InBox t r s p d) :
    w.l≤light (child i p d)/p ∧ light (child i p d)/p≤w.h := by
  have hp := e.positive
  have hp₀ := Rat.le_of_lt hp
  obtain ⟨l,h⟩ := g.bounds e
  obtain ⟨a,b⟩ := raw_bounds g e i
  have h₀ : 0≤vmin i s := by
    have := g.t₀
    have := g.t₁
    unfold vmin
    split <;> grind
  have h₁ := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans w.low a) hp₀
  have h₂ := Rat.mul_le_mul_of_nonneg_right h (show 0≤w.l+vmax i s by have := w.lo;grind)
  have h₃ := Rat.mul_le_mul_of_nonneg_left b hp₀
  have h₄ := w.rev
  have h₅ := Rat.mul_le_mul_of_nonneg_left a hp₀
  have h₆ := Rat.mul_le_mul_of_nonneg_right l (show 0≤w.h+vmin i s by have := w.nn;grind)
  rw [child_raw e,rat_le_div_iff hp,rat_div_le_iff hp]
  rcases w.high with hr|hr
  · have := Rat.mul_le_mul_of_nonneg_left hr hp₀
    unfold light
    split <;> grind
  unfold light
  split <;> grind

theorem Span.population (w : Span g i) (e : InBox t r s p d) :
    p*w.l≤light (child i p d) ∧ light (child i p d)≤p*w.h := by
  have h := w.bounds e
  rw [rat_le_div_iff e.positive,rat_div_le_iff e.positive] at h
  grind

end Boxes

end VariableTree.Analysis
