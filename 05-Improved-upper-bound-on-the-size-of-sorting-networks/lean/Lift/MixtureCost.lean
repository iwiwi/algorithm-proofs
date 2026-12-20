module

public import Lift.RayPrice

/-! # One common coefficient for both component prices -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace StepCost

open Strip

/-- A single exact convex weight can be used even if the two
inexact costs are always mixed at their more expensive endpoint. -/
theorem end_cost {x y a b f l r z : QReal} (hx : x≤a) (hy : y≤b)
    (hf : 0≤f) (hf' : f≤1) (hl : l≤f) (hr : f≤r)
    (u : l*a+(1-l)*b ≤ z) (v : r*a+(1-r)*b ≤ z) :
    f*x+(1-f)*y ≤ z := by
  have h₁ := mul_le_left hx hf
  have h₂ := mul_le_left hy (show 0≤1-f by grind)
  rcases total a b with ha|ha
  · have h := mul_le_right hl (show 0≤b-a by grind)
    grind
  · have h := mul_le_right hr (show 0≤a-b by grind)
    grind

/-- At a grid point mix the two rays using fraction x. Mix these
results by any binary tree of convex combinations. A leaf can also
be a constant child or the price pair (0,0). Both indices are
expressed in the orientation of the parent. The scalar is the
interpolated v and the final coordinate bounds the weighted cost. -/
inductive Rays (T : Family) (h : History) (q : Rat) (side : Bool)
    (x : Rat) (weight : QReal) : Plane → QReal → QReal → Prop
  | pair {A B : Plane} {v a b l r z : QReal}
      (ha : Facing T h q A) (hb : Facing T h q B)
      (as₁ : component A side = 4*v) (as₂ : component B side = v)
      (ao₁ : component A (!side) = v) (ao₂ : component B (!side) = 4*v)
      (hu : weight*A.a ≤ a) (hv : weight*B.a ≤ b)
      (hl : l≤ofRat (fraction x)) (hr : ofRat (fraction x)≤r)
      (first : l*a+(1-l)*b ≤ z) (last : r*a+(1-r)*b ≤ z) :
      Rays T h q side x weight (A.blend B (ofRat (fraction x))) v z
  | mix {A B : Plane} {v w f a b z : QReal}
      (ha : Rays T h q side x weight A v a)
      (hb : Rays T h q side x weight B w b)
      (hf : 0≤f) (hf' : f≤1)
      (cost : f*a+(1-f)*b≤z) :
      Rays T h q side x weight (A.blend B f) (f*v+(1-f)*w) z

private theorem blend_component (A B : Plane) (s : Bool) (f : QReal) :
    component (A.blend B f) s = f*component A s+(1-f)*component B s := by
  cases s <;> rfl

theorem Rays.read {T : Family} {h : History} {q : Rat} {s : Bool}
    {x : Rat} {m : QReal} {A : Plane} {v z : QReal}
    (hx : 0≤x) (hx' : x≤1) (a : Rays T h q s x m A v z) :
    Mixture T h q A ∧
    component A s = (1+3*ofRat (fraction x))*v ∧
    component A (!s) = (4-3*ofRat (fraction x))*v ∧ m*A.a ≤ z := by
  obtain ⟨h₀,h₁⟩ := fraction_range hx hx'
  have hf := embed_nn h₀
  have hg : ofRat (fraction x) ≤ 1 := by rw [← embed_one];exact ofRat_le_ofRat.mpr h₁
  induction a with
  | pair ha hb as₁ as₂ ao₁ ao₂ hu hv hl hr hu' hv' =>
    have := end_cost hu hv hf hg hl hr hu' hv'
    refine ⟨.mix hf hg (.one ha) (.one hb),?_,?_,?_⟩
    · rw [blend_component,as₁,as₂];grind
    · rw [blend_component,ao₁,ao₂];grind
    · simp only [Plane.blend];grind
  | mix _ _ h0 h1 cost a b =>
    obtain ⟨ha,hs,ho,hc⟩ := a
    obtain ⟨hb,hs',ho',hc'⟩ := b
    refine ⟨.mix h0 h1 ha hb,?_,?_,?_⟩
    · rw [blend_component,hs,hs'];grind
    · rw [blend_component,ho,ho'];grind
    · have h := end_cost hc hc' h0 h1 (le_refl _) (le_refl _) cost cost
      simp only [Plane.blend];grind

end StepCost

end VariableTree.Analysis
