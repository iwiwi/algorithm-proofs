module

public import Lift.PositiveInverse

/-! # Coverage of a closed rectangle -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Sweep

abbrev Active := Idx → Prop

/-- An accepted comparison and its enclosures over the entire box.
Both the rational trial and the bounds in Test are uniform. -/
def Paid (w : Strip.Units) (c : Sheet) (h : History) (t r : Bool)
    (s : Box) (i : Idx) : Prop :=
  ∃ x : Test (c.b i), ∀ p d, InBox t r s p d → ∀ j, Nonempty (AtPoint w c h i x p d j)

/-- Finite certificates. A split keeps every remaining row on both
closed halves. A group of rows may be discharged if every one has
a successful trial. A discarded orientation must be impossible. -/
inductive Cover (w : Strip.Units) (c : Sheet) (h : History) (t r : Bool) :
    Box → Active → Prop
  | skip {s E} (e : Exclude t s r) : Cover w c h t r s E
  | empty {s E} (hx : ∀ i, ¬E i) : Cover w c h t r s E
  | remove {s E D} (clear : ∀ i, E i → ¬D i → Paid w c h t r s i)
      (rest : Cover w c h t r s D) : Cover w c h t r s E
  | horizontal {s E} (m : Rat)
      (l : Cover w c h t r {s with b:=m} E)
      (u : Cover w c h t r {s with a:=m} E) : Cover w c h t r s E
  | vertical {s E} (m : Rat)
      (l : Cover w c h t r {s with hi:=m} E)
      (u : Cover w c h t r {s with lo:=m} E) : Cover w c h t r s E

theorem Cover.point {w : Strip.Units} {c : Sheet} {h : History} {t r : Bool}
    {s : Box} {E : Active} {p d : Rat} {i : Idx}
    (tree : Cover w c h t r s E) (where_ : InBox t r s p d) (use : E i) (j : Split) :
    Nonempty (StepCost.Trial w c.family h p d (c.row h p i j)) := by
  induction tree with
  | skip e => exact False.elim (e.impossible where_)
  | empty hx => exact False.elim (hx i use)
  | @remove s E D clear rest ih =>
    by_cases he : D i
    · exact ih where_ he
    obtain ⟨x,hx⟩ := clear i use he
    obtain ⟨ok⟩ := hx p d where_ j
    exact ok.trial where_.positive where_.half
  | horizontal m _ _ ih₀ ih₁ =>
    rcases where_.xsplit m with left|right
    · exact ih₀ left use
    · exact ih₁ right use
  | vertical m _ _ ih₀ ih₁ =>
    rcases where_.tsplit m with left|right
    · exact ih₀ left use
    · exact ih₁ right use

end Sweep

end VariableTree.Analysis
