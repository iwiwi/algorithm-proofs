module

public import Lift.SegmentBound

/-! # From the finite table to price rows -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Boxes

open Scales Sweep Strip

structure Data extends Axis where
  b : Idx → Rat
  left : Idx → Rat
  right : Idx → Rat
  g : Split → Rat
  U : History → Idx → Split → Column → Rat
  bpos : ∀ i, 0≤b i
  lpos : ∀ i, 0≤left i
  rpos : ∀ i, 0≤right i
  gpos : ∀ j, 0≤g j
  free : b 0=0 ∧ left 0=0 ∧ right 0=0 ∧ g 0=0
  lo : ∀ h i j k, 1≤((2^42:Nat):Rat)*U h i j k
  hi : ∀ h k, U h 0 0 k ≤ 8

variable {t r : Bool} {s : Box} {p d z : Rat} {A : Data}
    {h : History} {i : Idx} {j : Split} {b : Band}

theorem Data.low (a : Data) (u : Pick) (h : History) (i : Idx) (j : Split) :
    1≤ofRat ((2^42:Nat):Rat)*u.val (a.U h i j) := by
  have hl := ofRat_le_ofRat.mpr (a.lo h i j u.j.castSucc)
  have hr := ofRat_le_ofRat.mpr (a.lo h i j u.j.succ)
  rw [embed_one,embed_mul] at hl hr
  have := mul_le_left hl (show 0≤1-u.f by have := u.hi;grind)
  have := mul_le_left hr u.lo
  unfold Pick.val;grind

theorem Data.high (a : Data) (u : Pick) (h : History) : u.val (a.U h 0 0)≤8 := by
  have hl := ofRat_le_ofRat.mpr (a.hi h u.j.castSucc)
  have hr := ofRat_le_ofRat.mpr (a.hi h u.j.succ)
  have := mul_le_left hl (show 0≤1-u.f by have := u.hi;grind)
  have := mul_le_left hr u.lo
  unfold Pick.val
  change _ ≤ ofRat 8
  grind

noncomputable def Data.sheet (a : Data) : Sheet :=
  ⟨a.b,a.left,a.right,a.g,fun h p i j => (a.pick p).val (a.U h i j),a.bpos,
    a.lpos,a.rpos,a.gpos,a.free,fun h _ _ _ i j => a.low _ h i j,fun h _ _ _ => a.high _ h⟩

structure ParentSpan (t : Bool) (s : Box) (b : Band) : Prop where
  low : b.l≤if t then 65 else s.a
  high : 64≤b.h ∨ t=false ∧ s.b≤b.h

theorem ParentSpan.read (a : ParentSpan t s b) (e : InBox t r s p d) (v : Axis) :
    b.contains ((v.pick p).val v.knot) := by
  apply Band.position (v.selected e.positive e.half)
  · exact .inr (le_trans (mul_le_right (ofRat_le_ofRat.mpr a.low)
      (ln_nonneg (by decide : (1:Rat)≤2))) (ln_bound e))
  rcases a.high with h|⟨ht,h⟩
  · exact .inl h
  subst t
  exact .inr (le_trans (show -ln p≤ofRat s.b*ln 2 from e.right)
    (mul_le_right (ofRat_le_ofRat.mpr h) (ln_nonneg (by decide))))

structure ParentCheck (A : Data) (h : History) (i : Idx) (t : Bool) (s : Box)
    (x : Test (A.b i)) where
  band : Band
  span : ParentSpan t s band
  floor : Split → Rat
  good : ∀ j, CheckLine A.toAxis band false (A.U h i j) (floor j)
  price : ∀ j, x.low≤floor j + A.g j*x.a

theorem ParentCheck.read {x : Test (A.b i)} (c : ParentCheck A h i t s x)
    (e : InBox t r s p d) (j : Split) :
    ofRat x.low≤A.sheet.value h p i j + ofRat (A.g j)*ofRat x.a := by
  have hl : ofRat (c.floor j)≤A.sheet.value h p i j :=
    (c.good j).read (c.span.read e A.toAxis)
  have hr := ofRat_le_ofRat.mpr (c.price j)
  rw [ofRat_add,embed_mul] at hr
  grind

end Boxes

end VariableTree.Analysis
