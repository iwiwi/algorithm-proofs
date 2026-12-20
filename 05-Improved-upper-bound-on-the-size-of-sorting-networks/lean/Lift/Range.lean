module

public import Lift.EntropyFactor

/-! # Logarithmic endpoints and the reciprocal chart -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep

/-- All inputs refer to endpoints. On the tail no positive lower
endpoint for p is required. The first interval uses x, the second y. -/
structure Range (t : Bool) (s : Box) where
  pl : Rat
  ph : Rat
  low : 0≤pl
  high : 0<ph
  limit : ph≤1/2
  first : 0<pl → t=false ∧ ln pl ≤ -(ofRat s.b*ln 2)
  last : -(ofRat (if t then 65 else s.a)*ln 2) ≤ ln ph
  t₀ : 0≤s.lo
  t₁ : s.hi≤1

variable {t r : Bool} {s : Box} {p d : Rat} {y k : QReal}

theorem ln_bound (e : InBox t r s p d) :
    ofRat (if t then 65 else s.a)*ln 2 ≤ -ln p := by
  cases t with
  | true => exact e.chart rfl
  | false => exact e.left

theorem Range.bounds (a : Range t s) (e : InBox t r s p d) : a.pl≤p ∧ p≤a.ph := by
  have hp := e.positive
  refine ⟨?_,le_of_ln_le hp a.high (by have := ln_bound e;have := a.last;grind)⟩
  by_cases hz : 0<a.pl
  · obtain ⟨ht,hl⟩ := a.first hz
    subst t
    have h : -ln p≤ofRat s.b*ln 2 := e.right
    exact le_of_ln_le hz hp (by grind)
  grind

/-- Lower and upper bounds on y and k. The two entropy expressions
need evaluations at rational arguments only. -/
structure Frame (t : Bool) (s : Box) extends Range t s where
  yl : Rat
  yh : Rat
  kl : Rat
  kh : Rat
  y₀ : 0≤yl
  y₁ : 0≤yh
  k₀ : 0≤kl
  k₁ : 0≤kh
  reciprocal : if t then yl≤s.a ∧ s.b≤yh else yl*s.b≤1 ∧ 1≤yh*s.a
  down : ofRat kl*(ln 2+ofRat yl*bar pl) ≤ ofRat yl
  up : ofRat yh ≤ ofRat kh*(ln 2+ofRat yh*bar ph)

theorem Frame.chart (a : Frame t s) (e : InBox t r s p d) (c : Coordinate p y k) :
    ofRat a.yl ≤ y ∧ y ≤ ofRat a.yh := by
  have h := a.reciprocal
  have hx := Sweep.density e.positive e.half
  have h₀ : 0< -ln p := by have := ell;grind
  have h₁ := c.first
  cases t with
  | true =>
    simp only [ite_true] at h
    have hl : ofRat s.a * (-ln p)≤ln 2 := e.left
    have hh : ln 2≤ofRat s.b * (-ln p) := e.right
    exact ⟨le_trans (ofRat_le_ofRat.mpr h.1) (cancel (by grind) h₀),
      le_trans (cancel (by grind) h₀) (ofRat_le_ofRat.mpr h.2)⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    have hl : ofRat s.a * ln 2≤ -ln p := e.left
    have hh : -ln p≤ofRat s.b * ln 2 := e.right
    have ha := mul_le_left hh (embed_nn a.y₀)
    have hb := mul_le_left hl (embed_nn a.y₁)
    have hc := mul_le_right (ofRat_le_ofRat.mpr h.1) (ln_nonneg (by decide : (1:Rat)≤2))
    have hd := mul_le_right (ofRat_le_ofRat.mpr h.2) (ln_nonneg (by decide : (1:Rat)≤2))
    rw [embed_mul,embed_one] at hc hd
    exact ⟨cancel (by grind) h₀,cancel (by grind) h₀⟩

theorem Frame.ratio (a : Frame t s) (e : InBox t r s p d) (c : Coordinate p y k) :
    ofRat a.kl ≤ k ∧ k ≤ ofRat a.kh := by
  obtain ⟨h₀,h₁⟩ := a.chart e c
  obtain ⟨l,h⟩ := a.bounds e
  have hp := e.positive
  have hq := e.half
  have hn := bar_nn (Rat.le_of_lt hp) (by grind)
  have hx : 0< (-ln p) := by have := ell;have := Sweep.density hp hq;grind
  have he : 0<bar p-ln p := by grind
  have ha := bar_mono a.low l hq
  have hb := bar_mono (Rat.le_of_lt hp) h a.limit
  have hc := c.entropy hp
  have hd := c.first
  constructor
  · have hg := mul_le_right h₀ (show 0≤ -ln p by grind)
    have h₂ := mul_le_left ha (embed_nn a.y₀)
    have h₃ := mul_le_left (show ofRat a.yl*(bar p-ln p)≤ln 2+ofRat a.yl*bar a.pl by grind)
      (embed_nn a.k₀)
    have ht := a.down
    by_cases hz : a.yl=0
    · rw [hz,embed_zero] at ht
      have h₄ : ofRat a.kl≤0 := cancel (by grind) ell
      have := c.kp;grind
    have h₄ : ofRat a.kl*(bar p-ln p) ≤ 1 :=
      cancel (by grind) (embed_pos (show 0<a.yl by have := a.y₀;grind))
    exact cancel (by grind) he
  · have hg := mul_le_right h₁ (show 0≤ -ln p by grind)
    have h₂ := mul_le_left hb (embed_nn a.y₁)
    have h₃ := mul_le_left (show ln 2+ofRat a.yh*bar a.ph ≤ ofRat a.yh*(bar p-ln p) by grind)
      (embed_nn a.k₁)
    have ht := a.up
    have h₄ : 1≤ofRat a.kh*(bar p-ln p) :=
      cancel (by grind) (show 0<ofRat a.yh by have := c.yp;grind)
    exact cancel (by grind) he

end Boxes

end VariableTree.Analysis
