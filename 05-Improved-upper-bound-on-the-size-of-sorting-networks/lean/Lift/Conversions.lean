module

public import Lift.Unfolded

/-! # Verifying both conversion factors with endpoint data -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep Strip StepCost

variable {t r : Bool} {s : Box} {p d m W f : Rat} {g : Frame t s} {i : Bool}
    {w : Units} {y k : QReal}

structure Weight (g : Frame t s) (i : Bool) (m W : Rat) where
  R : Rat
  u : Rat
  pos : 0<u
  base : 0<R
  bound : Maximum g R i
  power : alpha*ln R≤ln u
  upper : m*u≤2*W
  nn : 0≤W

theorem Weight.read (a : Genuine w) (c : Weight g i m W)
    (e : InBox t r s p d) (hm : 0≤m) :
    ∃ v : QReal, 2*v*w.P p = w.P (light (child i p d)) ∧
        0≤ofRat m*v ∧ ofRat m*v≤ofRat W := by
  obtain ⟨hl,hh⟩ := child_range e i
  obtain ⟨hp,hq⟩ := fold_range hl hh
  by_cases hz : light (child i p d)=0
  · rw [hz,a.at_zero.1]
    exact ⟨0,by grind,by grind,by have := embed_nn c.nn;grind⟩
  have hp' := e.positive
  have hp₁ := e.half
  have hx := Ppos w hp' hp₁
  have hy := w.nn hp hq
  obtain ⟨v,hv,hv'⟩ := Sweep.reciprocal (rat_div_pos hp' (by decide : (0:Rat)<2))
    (2*w.P p) (by
      rw [show 2*(p/2)=p by have := rat_div_mul_cancel (a:=p) (by decide : (2:Rat)≠0);grind]
      exact w.lower _ (Rat.le_of_lt hp') hp₁)
  let z := v*w.P (light (child i p d))
  have he : 2*z*w.P p = w.P (light (child i p d)) := by
    have := congrArg (fun j => j*w.P (light (child i p d))) hv
    unfold z;grind
  have h₀ := Scales.upper a hp' hp₁ (show 0<light (child i p d) by grind) hq
    c.pos c.base (c.bound.read e) c.power
  have h₁ := mul_le_left h₀ (embed_nn hm)
  have h₂ := mul_le_right (ofRat_le_ofRat.mpr c.upper) (w.nn (Rat.le_of_lt hp') hp₁)
  simp only [embed_mul,embed_two] at h₂
  refine ⟨z,he,mul_nn (embed_nn hm) (mul_nn hv' hy),?_⟩
  have h₃ := congrArg (fun x => ofRat m*x) he
  exact cancel (by grind) hx

inductive Discount (g : Frame t s) (i : Bool) (j : Span g i) (f : Rat) : Prop
  | zero (hz : f=0)
  | pos {b q : Rat}
      (hf : 0<f) (hb : 0<b) (hl : 0<j.l)
      (c₀ : b*(1-g.pl*j.l)≤1-g.pl) (c₁ : b*(1-g.ph*j.l)≤1-g.ph)
      (cap : q≤1/2) (ub : q=1/2 ∨ g.ph*j.h≤q)
      (left : End f b j.l (bar q-bar g.pl) (ofRat g.kl) (ofRat g.kh))
      (right : End f b j.h (bar q-bar g.pl) (ofRat g.kl) (ofRat g.kh))

theorem Discount.read {j : Span g i} (a : Genuine w) (v : Discount g i j f)
    (e : InBox t r s p d) (c : Coordinate p y k) :
    ofRat f*w.D (light (child i p d))≤w.D p := by
  obtain ⟨hl,hh⟩ := child_range e i
  obtain ⟨hx,hu⟩ := fold_range hl hh
  have hp := e.positive
  have hq := e.half
  cases v with
  | zero hz =>
    rw [hz,embed_zero];have := w.dpos _ (Rat.le_of_lt hp) hq;grind
  | @pos b q hf hb vl bl bh cap ub left right =>
    obtain ⟨h₀,h₁⟩ := g.bounds e
    obtain ⟨h₂,h₃⟩ := j.population e
    obtain ⟨h₄,h₅⟩ := j.bounds e
    have h₆ : light (child i p d)≤q := by
      have := Rat.mul_le_mul_of_nonneg_right h₁ j.nn
      grind
    have h₇ : 0<light (child i p d) := by have := rat_mul_pos hp vl;grind
    have h₈ : b*(1-light (child i p d))≤1-p := by
      have := Rat.mul_le_mul_of_nonneg_left h₂ (Rat.le_of_lt hb)
      by_cases h : 0≤1-b*j.l
      · have := Rat.mul_le_mul_of_nonneg_right h₁ h
        grind
      have := Rat.mul_le_mul_of_nonneg_right h₀ (show 0≤b*j.l-1 by grind)
      grind
    have hd := bar_mono hx h₆ cap
    have hd' := bar_mono g.low h₀ hq
    obtain ⟨hk,hk'⟩ := g.ratio e c
    exact Scales.lower a c hp hq h₇ hu (by rw [Rat.mul_comm,
      rat_div_mul_cancel (Rat.ne_of_gt hp)]) hf hb h₈ (by grind)
      hk hk' vl h₄ h₅ left right

end Boxes

end VariableTree.Analysis
