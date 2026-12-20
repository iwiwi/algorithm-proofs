module

public import Lift.TailPick

/-! # Finite allowance tests for a child -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep Strip StepCost

structure Prices where
  z : Rat
  f : Rat
  g : Rat
  k : Rat
  prev : Rat

def Prices.limits (u : Prices) : Limits :=
  ⟨u.z,ofRat u.f,ofRat u.g,ofRat u.k,ofRat u.prev⟩

def parentK (A : Data) (a : Idx) (i : Bool) := if i then A.right a else A.left a

theorem parentK_eq (A : Data) (a : Idx) (j : Split) (h : History) (p : Rat) (i : Bool) :
    component (A.sheet.row h p a j) i = ofRat (parentK A a i) := by cases i <;> rfl

variable {t r i : Bool} {s : Box} {p d f m W B C u : Rat} {b : Band}
    {g : Frame t s} {j : Span g i} {a : Idx} {w : Units} {A : Data} {h : History}

structure Allowed (g : Frame t s) (i : Bool) (v : Prices) (m f : Rat) : Prop where
  slope : if i then v.z≤s.lo else v.z*(1-g.pl)≤g.pl*s.lo
  factors : Rates v.limits m v.z (ofRat f)

theorem Allowed.read {v : Prices} (l : Allowed g i v m f) (e : InBox t r s p d) :
    Rates v.limits m (rate i p d) (ofRat f) := by
  have h₀ := l.factors
  refine { h₀ with high:=?_ }
  have h₁ := l.slope
  cases i with
  | true => exact Rat.le_trans (show v.z≤s.lo from h₁) (g.split e).1
  | false => exact g.leftRate e h₀.low h₁

inductive MethodCheck (A : Data) (a : Idx) (h : History) (r i : Bool) (b : Band)
    (g : Frame t s) (W B C u : Rat) (v : Prices) : Prop
  | ordinary {G K : Rat} (rows : Mix A h r i b v.z W B G K C)
      (limit : G≤v.g*u+v.prev*parentK A a i) (scalar : K≤v.k*u)
  | tail (fee : Fee A h r i b g W B C)

structure Port (A : Data) (a : Idx) (h : History) (r i : Bool) (g : Frame t s)
    (m u C : Rat) where
  window : Span g i
  band : Band
  lookup : ChildSpan window band
  W : Rat
  weight : Weight g i m W
  F : Rat
  disc : Discount g i window F
  limits : Prices
  allowed : Allowed g i limits m F
  B : Rat
  base : B≤limits.f*(History.rho*A.b a+u)
  nonnegative : 0≤C
  price : MethodCheck A a h r i band g W B C u limits

private theorem constant (a : Genuine w) (e : InBox t r s p d) (hc : 0≤C)
    (hz : light (child i p d)=0) (P : Plane) (h : History) (m u : Rat) :
    ∃ o, Nonempty (Child w A.sheet.family p P (ofRat u) i h m
      (child i p d) (rate i p d) o (ofRat C)) := by
  have hq : child i p d=0 ∨ child i p d=1 := by unfold light at hz;split at hz <;> grind
  let o : Offer := ⟨flat 0,0,0,0,true⟩
  let l : Limits := ⟨0,0,0,0,0⟩
  have hr : 0≤rate i p d := by
    have := e.positive
    have := e.half
    unfold rate;split <;> exact rat_div_nonneg e.nonnegative (by grind)
  refine ⟨o,⟨⟨l,?_,?_,?_,?_,?_,.tail rfl (.one (.constant hq)) ?_⟩⟩⟩
  · exact ⟨le_refl _,Rat.le_refl,hr,by change ofRat m*0≤0;grind,
      by change ofRat m*ln 2*0≤0*_;grind,by change 5*ofRat m*0≤0*_;grind,
      by change ofRat m*ln 2*0≤2*0*_*_;grind⟩
  · rw [hz,a.at_zero.1];change 2*0*w.P p=0;grind
  · have := w.dpos _ (Rat.le_of_lt e.positive) e.half
    change 0*_≤_;grind
  · simp only [o,Offer.charge,hz,a.at_zero.2,ite_true];grind
  · change 0≤0*_;grind
  · have := embed_nn hc
    simp only [o,Offer.cost];grind

end Boxes


namespace Boxes

open Scales Sweep Strip StepCost

variable {t r i : Bool} {s : Box} {p d m u C : Rat} {k y : QReal}
    {g : Frame t s} {a : Idx} {w : Units} {A : Data} {h : History}

theorem Port.read (v : Port A a h r i g m u C)
    (scale : Genuine w) (e : InBox t r s p d) (c : Coordinate p y k)
    (hm : 0≤m) (h₀ : History) (j : Split) :
    ∃ o, Nonempty (Child w A.sheet.family p (A.sheet.row h₀ p a j) (ofRat u) i h m
      (child i p d) (rate i p d) o (ofRat C)) := by
  by_cases hz : light (child i p d)=0
  · exact constant scale e v.nonnegative hz _ _ _ _
  have hp : 0<light (child i p d) := by have := (minority e i).1;grind
  have hb := v.lookup.read e hp A.toAxis
  have hf := v.disc.read scale e c
  have hr := v.allowed.read e
  obtain ⟨l,hl,hn,hw⟩ := v.weight.read scale e hm
  have hu := ofRat_le_ofRat.mpr v.base
  rw [embed_mul,ofRat_add,embed_mul] at hu
  cases v.price with
  | @ordinary G K rows limit scalar =>
    obtain ⟨Y,hY,hy,hg⟩ := rows.read e hp hb hn hw
    let o : Offer := ⟨Y,l,ofRat v.F,0,false⟩
    refine ⟨o,⟨⟨v.limits.limits,hr,hl,hf,?_,?_,
      .ordinary rfl rfl (v:=ofRat K) hY ?_ ?_⟩⟩⟩
    · simp only [o,Offer.charge,Bool.false_eq_true,ite_false];grind
    · change Y.b≤_
      rw [hy];exact hu
    · have h := ofRat_le_ofRat.mpr limit
      rw [ofRat_add,embed_mul,embed_mul] at h
      change Y.g≤_
      rw [hg,parentK_eq];exact h
    · have h := ofRat_le_ofRat.mpr scalar
      rw [embed_mul] at h
      exact h
  | tail fee =>
    obtain ⟨Y,y',k',hY,hy,c',cost⟩ := fee.read e c hp hb hn hw
    let o : Offer := ⟨Y,l,ofRat v.F,k'*premium Y,true⟩
    refine ⟨o,⟨⟨v.limits.limits,hr,hl,hf,?_,?_,.tail rfl hY cost⟩⟩⟩
    · exact pay hp (minority e i).2 c'
    · change Y.b≤_
      rw [hy];exact hu

end Boxes

end VariableTree.Analysis
