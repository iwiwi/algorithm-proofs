module

public import Lift.QuotedTerms

/-! # A finite certificate with logarithmic endpoint tests -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep Strip

variable {A : Data} {w : Units} {t r : Bool} {s : Box} {h : History}

/-- A successful comparison. Every input quantity is rational. The
tests use rational arithmetic and logarithms of positive rationals.
No field quantifies over the points of the box. -/
structure Ticket (A : Data) (h : History) (t r : Bool) (s : Box) (i : Idx) where
  test : Test (A.b i)
  frame : Frame t s
  split : Meter frame test
  group : ParentCheck A h i t s test
  left : Port A i h.lower r false frame h.weight test.u test.L
  right : Port A i h.upper r true frame h.reflect.weight test.u test.R

private theorem nonnegative (h : History) : 0≤h.weight := by
  cases h <;> decide +kernel

theorem Ticket.paid {i : Idx} (a : Ticket A h t r s i) (g : Genuine w) :
    Paid w A.sheet h t r s i := by
  refine ⟨a.test,?_⟩
  intro p d e j
  obtain ⟨y,k,c⟩ := coordinate e.positive e.half
  obtain ⟨B,⟨hb⟩⟩ := a.left.read g e c (nonnegative _) h j
  obtain ⟨C,⟨hc⟩⟩ := a.right.read g e c (nonnegative _) h j
  exact ⟨⟨a.split.read e c,a.group.read e j,B,C,hb,hc⟩⟩

inductive Tree (A : Data) (h : History) (t r : Bool) : Box → Active → Prop
  | skip {s E} (a : Range t s) (nn : 0≤s.hi)
      (test : if r then a.ph*(1+s.hi)<1/2 else 1/2<a.pl*(1+s.lo)) : Tree A h t r s E
  | done {s E} (all : ∀ i, ¬E i) : Tree A h t r s E
  | reduce {s E D} (table : ∀ i, E i → ¬D i → Nonempty (Ticket A h t r s i))
      (next : Tree A h t r s D) : Tree A h t r s E
  | divideX {s E} (m : Rat)
      (l : Tree A h t r {s with b:=m} E)
      (u : Tree A h t r {s with a:=m} E) : Tree A h t r s E
  | divideT {s E} (m : Rat)
      (l : Tree A h t r {s with hi:=m} E)
      (u : Tree A h t r {s with lo:=m} E) : Tree A h t r s E

theorem Tree.read {E : Active} (a : Tree A h t r s E) (g : Genuine w) :
    Cover w A.sheet h t r s E := by
  induction a with
  | @skip s E a nn test =>
    have := a.t₀
    cases r with
    | true => exact .skip (.high (fun _ _ e => (a.bounds e).2) (by grind) test)
    | false => exact .skip (.low (fun _ _ e => (a.bounds e).1) (by grind) test)
  | done stop => exact .empty stop
  | reduce table _ next =>
    refine .remove ?_ next
    intro i before after
    obtain ⟨x⟩ := table i before after
    exact x.paid g
  | divideX m _ _ l u => exact .horizontal m l u
  | divideT m _ _ l u => exact .vertical m l u

end Boxes

end VariableTree.Analysis
