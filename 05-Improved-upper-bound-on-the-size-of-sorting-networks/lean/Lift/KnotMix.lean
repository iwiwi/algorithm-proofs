module

public import Lift.ChildLines

/-! # Rational mixtures on the two price rays -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep Strip StepCost

def blendQ (f u v : Rat) := f*u+(1-f)*v

theorem embed_blend (f u v : Rat) : ofRat (blendQ f u v) =
    ofRat f*ofRat u+(1-ofRat f)*ofRat v := by
  simp only [blendQ,ofRat_add,ofRat_sub,embed_mul,embed_one]

/-- Either choose the two rows on the component rays at a common
base and split price, or average any two such decisions. The result
records the three prices and a bound on the weighted cost. -/
inductive Mix (A : Data) (h : History) (r i : Bool) (b : Band) (z W : Rat) :
    Rat → Rat → Rat → Rat → Prop
  | pair {a d : Key} {u v K C : Rat}
      (first : Line A h (fold i r) b a u) (second : Line A h (fold i r) b d v)
      (base : d.base A=a.base A) (price : d.splitPrice A=a.splitPrice A)
      (one : a.k A (index (fold i r) i)=4*K) (two : d.k A (index (fold i r) i)=K)
      (three : a.k A (index (fold i r) (!i))=K) (four : d.k A (index (fold i r) (!i))=4*K)
      (cost : blendQ (fraction z) (W*u) (W*v)≤C) :
      Mix A h r i b z W (a.base A) (a.splitPrice A) K C
  | mix {b₀ g₀ k₀ c₀ b₁ g₁ k₁ c₁ f C : Rat}
      (left : Mix A h r i b z W b₀ g₀ k₀ c₀) (right : Mix A h r i b z W b₁ g₁ k₁ c₁)
      (positive : 0≤f) (upper : f≤1) (cost : blendQ f c₀ c₁ ≤ C) :
      Mix A h r i b z W (blendQ f b₀ b₁) (blendQ f g₀ g₁) (blendQ f k₀ k₁) C

variable {t r i : Bool} {s : Box} {p d z W B G K C : Rat} {b : Band}
    {A : Data} {h : History} {w : QReal}

private theorem line_cost {f : Bool} {u q : Rat} {a : Key} (e : Line A h f b a u)
    (hb : b.contains ((A.pick (light q)).val A.knot)) (hn : 0≤w) (hw : w≤ofRat W) :
    w*(a.plane A h f q).a ≤ ofRat (W*u) := by
  rw [embed_mul]
  exact le_trans (mul_le_left (e.read hb) hn) (mul_le_right hw (embed_nn e.nonnegative))

theorem Mix.read (c : Mix A h r i b z W B G K C)
    (e : InBox t r s p d) (hp : 0<light (child i p d))
    (hb : b.contains ((A.pick (light (child i p d))).val A.knot))
    (hn : 0≤w) (hw : w≤ofRat W) :
    ∃ Y, Rays A.sheet.family h (child i p d) i z w Y (ofRat K) (ofRat C) ∧
      Y.b=ofRat B ∧ Y.g=ofRat G := by
  induction c with
  | @pair a d' u v K C first second base price one two three four cost =>
    obtain ⟨ha,hg,hi⟩ := a.price A h (fold i r) (child i p d)
    obtain ⟨hd,hg',hi'⟩ := d'.price A h (fold i r) (child i p d)
    have ht := ofRat_le_ofRat.mpr cost
    rw [embed_blend] at ht
    refine ⟨_,.pair (a.facing A h e hp) (d'.facing A h e hp) ?_ ?_ ?_ ?_
      (line_cost first hb hn hw) (line_cost second hb hn hw) (le_refl _) (le_refl _) ht ht,?_,?_⟩
    · rw [hi,one,embed_mul];rfl
    · rw [hi',two]
    · rw [hi,three]
    · rw [hi',four,embed_mul];rfl
    · simp only [Plane.blend,ha,hd,base];grind
    · simp only [Plane.blend,hg,hg',price];grind
  | @mix b₀ g₀ k₀ c₀ b₁ g₁ k₁ c₁ f C _ _ positive upper cost hl hr =>
    obtain ⟨Y,hY,hYb,hYg⟩ := hl
    obtain ⟨Z,hZ,hZb,hZg⟩ := hr
    have ht := ofRat_le_ofRat.mpr cost
    rw [embed_blend] at ht
    have hv := ofRat_le_ofRat.mpr upper
    rw [embed_one] at hv
    refine ⟨Y.blend Z (ofRat f),?_,?_,?_⟩
    · rw [embed_blend];exact .mix hY hZ (embed_nn positive) hv ht
    · simp only [Plane.blend,hYb,hZb,embed_blend]
    · simp only [Plane.blend,hYg,hZg,embed_blend]

end Boxes

end VariableTree.Analysis
