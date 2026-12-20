module

public import Lift.Conversions

/-! # Sampling a piecewise linear table at the clipped logarithm -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep

abbrev Column := Fin 240
abbrev Gap := Fin 239

structure Axis where
  knot : Column → Rat
  start : knot 0=1
  finish : knot 239=64
  strict : ∀ j : Gap, knot j.castSucc<knot j.succ

structure Pick where
  j : Gap
  f : QReal
  lo : 0≤f
  hi : f≤1

def Pick.val (k : Pick) (a : Column → Rat) :=
  (1-k.f)*ofRat (a k.j.castSucc)+k.f*ofRat (a k.j.succ)

variable {p : Rat} {x : QReal}

theorem Pick.bounds (k : Pick) (a : Axis) :
    ofRat (a.knot k.j.castSucc) ≤ k.val a.knot ∧ k.val a.knot ≤ ofRat (a.knot k.j.succ) := by
  have h := ofRat_le_ofRat.mpr (Rat.le_of_lt (a.strict k.j))
  have := mul_le_left h k.lo
  have := mul_le_left h (show 0≤1-k.f by have := k.hi;grind)
  unfold val;grind

theorem interpolate (a : Axis) (x : QReal) (hl : 1≤x) (hh : x≤ofRat 64) :
    ∃ k : Pick, k.val a.knot=x := by
  have h₀ : ofRat (a.knot 0) ≤ x := by rwa [a.start,embed_one]
  have h₁ : x ≤ ofRat (a.knot (Fin.last 239)) := by
    change x ≤ ofRat (a.knot 239);rwa [a.finish]
  obtain ⟨j,hj,hj'⟩ := segment (n:=239) (fun j => ofRat (a.knot j)) x (by decide) h₀ h₁
  let l := a.knot j.castSucc
  let h := a.knot j.succ
  have he : 0<h-l := by have hz : l<h := a.strict j;grind
  let u := ofRat (h-l)⁻¹
  have hu : u*ofRat (h-l)=1 := by unfold u;rw [← embed_mul,Rat.inv_mul_cancel _ (by grind),embed_one]
  have hp := embed_nn (Rat.le_of_lt (rat_inv_pos he))
  have hl : ofRat l≤x := hj
  have hh : x≤ofRat h := hj'
  have hlo : 0≤u*(x-ofRat l) := mul_nn hp (by grind)
  have hhi : u*(x-ofRat l) ≤1 := by
    rw [←hu]
    exact mul_le_left (by rw [ofRat_sub];grind) hp
  rw [ofRat_sub] at hu
  have := congrArg (fun v => v*(x-ofRat l)) hu
  refine ⟨⟨j,u*(x-ofRat l),hlo,hhi⟩,?_⟩
  change (1-u*(x-ofRat l))*ofRat l+u*(x-ofRat l)*ofRat h=x
  grind

def Selected (p : Rat) (x : QReal) :=
  1≤x ∧ x≤ofRat 64 ∧ x*ln 2 ≤ -ln p ∧ (x*ln 2 = -ln p ∨ x=ofRat 64)

theorem select (a : Axis) (p : Rat) :
    ∃ k : Pick, 0<p → p≤1/2 → Selected p (k.val a.knot) := by
  by_cases hp : 0<p ∧ p≤1/2
  · obtain ⟨h₀,h₁⟩ := hp
    have he := density h₀ h₁
    obtain ⟨w,hw,_⟩ := reciprocal (by decide +kernel : (0:Rat)<1/3) (ln 2)
      (by rw [show (2:Rat)*(1/3)=2/3 by decide +kernel];exact ln_two_ge_two_thirds)
    let x := w*(-ln p)
    have hx : x*ln 2= -ln p := by
      have := congrArg (fun z => z*(-ln p)) hw
      unfold x;grind
    have hm : 1≤x := cancel (by grind) ell
    rcases total x (ofRat 64) with hn|hn
    · obtain ⟨k,hk⟩ := interpolate a x hm hn
      exact ⟨k,fun _ _ => by rw [hk]; exact ⟨hm,hn,by grind,.inl hx⟩⟩
    have hl : 1≤ofRat 64 := by exact ofRat_le_ofRat.mpr (by decide : (1:Rat)≤64)
    obtain ⟨k,hk⟩ := interpolate a _ hl (le_refl _)
    have := mul_le_right hn (show 0≤ln 2 by have := ell;grind)
    exact ⟨k,fun _ _ => by rw [hk]; exact ⟨hl,le_refl _,by grind,.inr rfl⟩⟩
  exact ⟨⟨0,0,le_refl 0,by grind⟩,fun _ _ => by grind⟩

noncomputable def Axis.pick (a : Axis) (p : Rat) := Classical.choose (select a p)

theorem Axis.selected (a : Axis) (hp : 0<p) (hq : p≤1/2) :
    Selected p ((a.pick p).val a.knot) := Classical.choose_spec (select a p) hp hq

end Boxes

end VariableTree.Analysis
