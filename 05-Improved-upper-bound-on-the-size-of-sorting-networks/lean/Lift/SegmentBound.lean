module

public import Lift.SamplingGrid

/-! # Rational endpoint tests for the linear interpolant -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep

structure Band where
  l : Rat
  h : Rat
  lo : l≤64
  hi : 1≤h

def Band.contains (b : Band) (x : QReal) := ofRat b.l≤x ∧ x≤ofRat b.h

theorem Band.position {p : Rat} {x : QReal} {b : Band} (k : Selected p x)
    (u : b.l≤1 ∨ ofRat b.l*ln 2 ≤ -ln p)
    (v : 64≤b.h ∨ -ln p ≤ ofRat b.h*ln 2) : b.contains x := by
  obtain ⟨ha,hd,hf,hc⟩ := k
  constructor
  · rcases u with h|h
    · exact le_trans (ofRat_le_ofRat.mpr h) ha
    rcases hc with e|e
    · exact cancel (by grind) ell
    exact le_trans (ofRat_le_ofRat.mpr b.lo) (by grind)
  · rcases v with h|h
    · exact le_trans hd (ofRat_le_ofRat.mpr h)
    exact cancel (le_trans hf h) ell

def margin (high : Bool) (A B c u v x : Rat) :=
  if high then c*(v-u) - A*(v-x) - B*(x-u) else A*(v-x) + B*(x-u) - c*(v-u)

/-- The only tests for a table entry are rational endpoint tests over
the finite knot intervals that intersect the argument band. -/
def CheckLine (a : Axis) (b : Band) (high : Bool) (V : Column → Rat) (c : Rat) : Prop :=
  ∀ j : Gap, let u := a.knot j.castSucc; let v := a.knot j.succ
    let f := margin high (V j.castSucc) (V j.succ) c u v
    u ≤ b.h → b.l ≤ v → 0≤f (max u b.l) ∧ 0≤f (min v b.h)

variable {a : Axis} {b : Band} {hi : Bool} {V : Column → Rat} {c : Rat}

private theorem line {k : Pick} (g : CheckLine a b hi V c) (z : b.contains (k.val a.knot)) :
    let u := a.knot k.j.castSucc
    let v := a.knot k.j.succ
    let A := V k.j.castSucc
    let B := V k.j.succ
    let F : QReal := ofRat A*ofRat v-ofRat B*ofRat u-ofRat c*(ofRat v-ofRat u)
    let G := ofRat B-ofRat A
    if hi then 0 ≤ -F+k.val a.knot*(-G) else 0 ≤ F+k.val a.knot*G := by
  obtain ⟨h₀,h₁⟩ := z
  obtain ⟨h₂,h₃⟩ := k.bounds a
  obtain ⟨h₄,h₅⟩ := g k.j (ofRat_le_ofRat.mp (le_trans h₂ h₁))
    (ofRat_le_ofRat.mp (le_trans h₀ h₃))
  have low : ofRat (max (a.knot k.j.castSucc) b.l) ≤ k.val a.knot := by
    rw [Rat.max_def];split <;> assumption
  have high : k.val a.knot ≤ ofRat (min (a.knot k.j.succ) b.h) := by
    rw [Rat.min_def];split <;> assumption
  have hl := embed_nn h₄
  have hh := embed_nn h₅
  cases hi <;>
    simp only [margin,Bool.false_eq_true,ite_true,ite_false,ofRat_add,ofRat_sub,embed_mul] at hl hh ⊢ <;>
    apply interval low high <;> grind

theorem CheckLine.read {k : Pick} (g : CheckLine a b hi V c) (z : b.contains (k.val a.knot)) :
    if hi then k.val V≤ofRat c else ofRat c≤k.val V := by
  have h := line g z
  have hp := a.strict k.j
  have hn := embed_pos (show 0<a.knot k.j.succ - a.knot k.j.castSucc by grind)
  rw [ofRat_sub] at hn
  cases hi <;> simp only [Pick.val,Bool.false_eq_true,ite_true,ite_false] at h ⊢ <;>
    apply cancel _ hn <;> grind

end Boxes

end VariableTree.Analysis
