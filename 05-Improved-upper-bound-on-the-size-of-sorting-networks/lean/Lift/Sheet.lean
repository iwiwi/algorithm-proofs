module

public import Lift.Charts

/-! # Uniform trial values for the twelve split prices -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Sweep

open StepCost Strip

abbrev Idx := Fin 280
abbrev Split := Fin 12

/-- The 280 indices are the pairs of a b knot with a component-price
pair. The remaining index selects a g knot. Density interpolation
enters only through the first coordinate of the row. -/
structure Sheet where
  b : Idx → Rat
  left : Idx → Rat
  right : Idx → Rat
  g : Split → Rat
  value : History → Rat → Idx → Split → QReal
  bpos : ∀ i, 0≤b i
  lpos : ∀ i, 0≤left i
  rpos : ∀ i, 0≤right i
  gpos : ∀ j, 0≤g j
  free : b 0=0 ∧ left 0=0 ∧ right 0=0 ∧ g 0=0
  lo : ∀ h p, 0<p → p≤1/2 → ∀ i j, 1≤ofRat ((2^42:Nat):Rat)*value h p i j
  hi : ∀ h p, 0<p → p≤1/2 → value h p 0 0 ≤ 8

def Sheet.row (c : Sheet) (h : History) (p : Rat) (i : Idx) (j : Split) : Plane :=
  ⟨c.value h p i j,ofRat (c.b i),ofRat (c.g j),ofRat (c.left i),ofRat (c.right i)⟩

def Sheet.family (c : Sheet) : Family :=
  fun h p A => ∃ i j, A=c.row h p i j

theorem Sheet.rows (c : Sheet) : Rows c.family := by
  constructor
  · rintro h p hp hp' _ ⟨i,j,rfl⟩
    exact ⟨⟨embed_nn (c.bpos _),embed_nn (c.gpos _),embed_nn (c.lpos _),
      embed_nn (c.rpos _)⟩,c.lo h p hp hp' i j⟩
  intro h p hp hp'
  refine ⟨_,c.hi h p hp hp',0,0,?_⟩
  obtain ⟨hb,hl,hr,hg⟩ := c.free
  simp only [row,hb,hl,hr,hg,embed_zero,flat]

/-- All fields are rationals, common to the closed box and all twelve
values in the group. L and R include the multiplicative weights.
No condition is imposed on how the trial was chosen. -/
structure Test (b : Rat) where
  u : Rat
  a : Rat
  i : Rat
  fee : Rat
  L : Rat
  R : Rat
  low : Rat
  base : Rat
  nonnegative : 0≤u
  upper : u≤9
  lower : base ≤ History.rho*(low+b*i)
  success : L+R+u*fee ≤ base

variable {w : Units} {c : Sheet} {h : History} {p d : Rat} {i : Idx} {j : Split}

theorem Test.comparison (x : Test (c.b i))
    (e : ofRat x.low ≤ c.value h p i j + ofRat (c.g j)*ofRat x.a) :
    ofRat x.L+ofRat x.R+ofRat x.u*ofRat x.fee ≤
      rhoQ*((c.row h p i j).a+(c.row h p i j).g*ofRat x.a+
        (c.row h p i j).b*ofRat x.i) := by
  have h₀ := ofRat_le_ofRat.mpr (Rat.le_trans x.success x.lower)
  simp only [embed_mul,ofRat_add] at h₀
  have h₁ := mul_le_left e rho_nn
  simp only [Sheet.row,rhoQ] at *
  grind

/-- The unverified enclosures needed at a point in the rectangle.
The child witnesses may depend on the point. Their cost bounds may
not depend on it, or on the parent split-price index. -/
structure AtPoint (w : Units) (c : Sheet) (h : History) (i : Idx)
    (x : Test (c.b i)) (p d : Rat) (j : Split) where
  bounds : Parent p d (ofRat x.a) (ofRat x.i) (ofRat x.fee)
  parent : ofRat x.low ≤ c.value h p i j + ofRat (c.g j)*ofRat x.a
  B : Offer
  C : Offer
  left : Child w c.family p (c.row h p i j) (ofRat x.u) false h.lower h.weight
    (p-d) (d/(1-p)) B (ofRat x.L)
  right : Child w c.family p (c.row h p i j) (ofRat x.u) true h.upper h.reflect.weight
    (p+d) (d/p) C (ofRat x.R)

end Sweep

end VariableTree.Analysis
