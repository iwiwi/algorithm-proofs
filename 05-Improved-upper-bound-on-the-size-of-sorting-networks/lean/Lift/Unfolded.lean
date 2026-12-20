module

public import Lift.KidShape

/-! # Quadratic upper bounds for child weights -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep Strip

private theorem compare_p {a p x z : Rat}
    (ha : a<1) (hp : p≤1) (hx : 0≤x)
    (h : 0≤(a-p)*(1-x)) (e : x*(1-a*x)≤z*(1-a)) : x*(1-p*x)≤z*(1-p) := by
  have ht := Rat.mul_le_mul_of_nonneg_right e (show 0≤1-p by grind)
  have := rat_mul_nonneg h hx
  apply Rat.le_of_mul_le_mul_right _ (show 0<1-a by grind)
  grind

private theorem top {a l h x z : Rat} (ha : 0≤a) (_hl : l≤x) (hh : x≤h)
    (side : 2*a*h≤1) (e : h*(1-a*h)≤z) : x*(1-a*x)≤z := by
  have h₀ := Rat.mul_le_mul_of_nonneg_left hh ha
  have h₁ := rat_mul_nonneg (show 0≤h-x by grind) (show 0≤1-a*(x+h) by grind)
  grind

private theorem bottom {a l x z : Rat} (ha : 0≤a) (hl : l≤x)
    (side : 1≤2*a*l) (e : l*(1-a*l)≤z) : x*(1-a*x)≤z := by
  have h₀ := Rat.mul_le_mul_of_nonneg_left hl ha
  have h₁ := rat_mul_nonneg (show 0≤x-l by grind) (show 0≤a*(x+l)-1 by grind)
  grind

private theorem vertex {a x z : Rat} (ha : 0<a) (e : 1≤4*a*z) : x*(1-a*x)≤z := by
  apply Rat.le_of_mul_le_mul_left _ (show 0<4*a by grind)
  have ht : 0≤(2*a*x-1)*(2*a*x-1) := by
    by_cases h : 0≤2*a*x-1
    · exact rat_mul_nonneg h h
    have h' : 0≤1-2*a*x := by grind
    have := rat_mul_nonneg h' h'
    grind
  grind

variable {t r : Bool} {s : Box} {p d R : Rat} {g : Frame t s} {i : Bool}

/-- Bounds on the unfolded quadratic. On the right use the applicable
endpoint, or the value at the vertex. A cap of two is always valid. -/
inductive Maximum (g : Frame t s) (R : Rat) : Bool → Prop
  | left (bound : vmax false s*(1-g.ph*vmax false s)≤R*(1-g.ph)) : Maximum g R false
  | up (side : 2*g.pl*vmax true s≤1)
      (bound : vmax true s*(1-g.pl*vmax true s)≤R*(1-g.pl)) : Maximum g R true
  | down (side : 1≤2*g.pl*vmin true s)
      (bound : vmin true s*(1-g.pl*vmin true s)≤R*(1-g.pl)) : Maximum g R true
  | middle (h : 0<g.pl) (bound : 1≤4*g.pl*R*(1-g.pl)) : Maximum g R true
  | cap (i : Bool) (bound : 2≤R) : Maximum g R i

theorem Maximum.read (a : Maximum g R i) (e : InBox t r s p d) :
    X (light (child i p d)) ≤ R*X p := by
  obtain ⟨hl,hr⟩ := g.bounds e
  obtain ⟨hx,hx'⟩ := raw_bounds g e i
  have ht := g.t₀
  have ht' := g.t₁
  have ha := g.limit
  have hb := g.low
  have hp := e.positive
  have hu : i=true → 1≤raw i p d := by
    intro hi
    subst i
    simp only [vmin,ite_true] at hx
    grind
  have hv : i=false → 0≤raw i p d ∧ raw i p d≤1 := by
    intro hi
    subst i
    simp only [vmin,vmax,Bool.false_eq_true,ite_false] at hx hx'
    grind
  have ht₂ : raw i p d≤2 := by
    unfold vmax at hx'
    split at hx' <;> grind
  have hn : 0≤raw i p d := by cases i <;> grind
  have aux : raw i p d*(1-p*raw i p d)≤R*(1-p) := by
    cases a with
    | left bound =>
      have := hv rfl
      have h₀ := Rat.mul_le_mul_of_nonneg_left
        (show vmax false s≤1 by simp only [vmax,Bool.false_eq_true,ite_false];grind) (Rat.le_of_lt g.high)
      exact compare_p (by grind) (by grind) hn
        (rat_mul_nonneg (by grind) (by grind)) (top (Rat.le_of_lt g.high) hx hx' (by grind) bound)
    | up side bound =>
      have := hu rfl
      exact compare_p (by grind) (by grind) hn (by
        have := rat_mul_nonneg (show 0≤p-g.pl by grind) (show 0≤raw true p d-1 by grind)
        grind) (top hb hx hx' side bound)
    | down side bound =>
      have := hu rfl
      exact compare_p (by grind) (by grind) hn (by
        have := rat_mul_nonneg (show 0≤p-g.pl by grind) (show 0≤raw true p d-1 by grind)
        grind) (bottom hb hx side bound)
    | middle h bound =>
      have := hu rfl
      exact compare_p (by grind) (by grind) hn (by
        have := rat_mul_nonneg (show 0≤p-g.pl by grind) (show 0≤raw true p d-1 by grind)
        grind) (vertex h (by grind))
    | cap _ b =>
      by_cases ht₃ : raw i p d≤1
      · have h₀ := rat_mul_nonneg (Rat.le_of_lt hp) (rat_mul_nonneg hn hn)
        have := Rat.mul_le_mul_of_nonneg_right b (show 0≤1-p by grind)
        grind
      apply compare_p (a:=0) (by grind) (by grind) hn _ (by grind)
      have := rat_mul_nonneg (Rat.le_of_lt hp) (show 0≤raw i p d-1 by grind)
      grind
  have := Rat.mul_le_mul_of_nonneg_left aux (Rat.le_of_lt hp)
  rw [Xlight,child_raw e];unfold X;grind

end Boxes

end VariableTree.Analysis
