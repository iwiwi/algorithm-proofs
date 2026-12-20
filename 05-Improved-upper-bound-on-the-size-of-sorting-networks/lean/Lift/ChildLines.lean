module

public import Lift.PriceData

/-! # Upper bounds for original and reflected table entries -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep Strip

variable {t r i : Bool} {s : Box} {p d q u : Rat} {g : Frame t s}
    {j : Span g i} {b : Band} {A : Data} {h : History}

structure ChildSpan (j : Span g i) (b : Band) : Prop where
  low : b.l≤1 ∨ (0<j.h ∧ ofRat b.l*ln 2+ln j.h ≤ ofRat (if t then 65 else s.a)*ln 2)
  high : 64≤b.h ∨ t=false ∧ 0<j.l ∧ ofRat s.b*ln 2≤ofRat b.h*ln 2+ln j.l

theorem minority (e : InBox t r s p d) (i : Bool) :
    0≤light (child i p d) ∧ light (child i p d)≤1/2 :=
  fold_range (child_range e i).1 (child_range e i).2

theorem ChildSpan.read (c : ChildSpan j b) (e : InBox t r s p d)
    (hp : 0<light (child i p d)) (v : Axis) :
    b.contains ((v.pick (light (child i p d))).val v.knot) := by
  apply Band.position (v.selected hp (minority e i).2)
  · rcases c.low with l|⟨h,l⟩
    · exact .inl l
    have := ln_mono hp (j.population e).2
    rw [ln_mul e.positive h] at this
    have := ln_bound e
    exact .inr (by grind)
  rcases c.high with h|⟨ht,hl,h⟩
  · exact .inl h
  subst t
  have hx : -ln p≤ofRat s.b*ln 2 := e.right
  have := ln_mono (rat_mul_pos e.positive hl) (j.population e).1
  rw [ln_mul e.positive hl] at this
  exact .inr (by grind)

structure Key where
  row : Idx
  split : Split

def Key.base (x : Key) (A : Data) := A.b x.row
def Key.splitPrice (x : Key) (A : Data) := A.g x.split
def Key.k (x : Key) (A : Data) (i : Bool) := if i then A.right x.row else A.left x.row

def turn (f : Bool) (h : History) := if f then h.reflect else h
def swap (f : Bool) (v : Plane) := if f then flip v else v
def index (f i : Bool) := if f then !i else i

noncomputable def Key.plane (x : Key) (A : Data) (h : History) (f : Bool) (q : Rat) :=
  swap f (A.sheet.row (turn f h) (light q) x.row x.split)

theorem Key.price (x : Key) (A : Data) (h : History) (f : Bool) (q : Rat) :
    (x.plane A h f q).b=ofRat (x.base A) ∧ (x.plane A h f q).g=ofRat (x.splitPrice A) ∧
    ∀ i, component (x.plane A h f q) i=ofRat (x.k A (index f i)) := by
  refine ⟨by cases f <;> rfl,by cases f <;> rfl,fun i => ?_⟩
  cases f <;> cases i <;> rfl

theorem Key.facing (x : Key) (A : Data) (h : History) (e : InBox t r s p d)
    (hp : 0<light (child i p d)) :
    Facing A.sheet.family h (child i p d) (x.plane A h (fold i r) (child i p d)) := by
  have he := orientation e i
  cases hf : fold i r with
  | false =>
    rw [hf] at he
    have hx : child i p d≤1/2 := he
    rw [fold_zero hx] at hp
    simp only [plane,swap,turn,Bool.false_eq_true,ite_false,fold_zero hx]
    exact .direct hp hx ⟨_,_,rfl⟩
  | true =>
    rw [hf] at he
    have hx : 1/2≤child i p d := he
    have hn : light (child i p d) = 1-child i p d := by unfold light;split <;> grind
    rw [hn] at hp
    simp only [plane,swap,turn,ite_true,hn]
    exact .reverse hp (by grind) ⟨_,_,rfl⟩

/-- Only the upper bound concerns the table argument. The remaining
four coordinates are fixed by the chosen knots. -/
structure Line (A : Data) (h : History) (f : Bool) (b : Band) (x : Key) (u : Rat) : Prop where
  nonnegative : 0≤u
  value : CheckLine A.toAxis b true (A.U (turn f h) x.row x.split) u

theorem Line.read {x : Key} {f : Bool} (v : Line A h f b x u)
    (z : b.contains ((A.pick (light q)).val A.knot)) : (x.plane A h f q).a≤ofRat u := by
  cases f <;> exact v.value.read z

end Boxes

end VariableTree.Analysis
