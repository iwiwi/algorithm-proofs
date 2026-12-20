module

public import Lift.Union

/-! # One fixed tree for all its nodes and all their input words -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {d D m : Nat}

def Good (D : Nat) : {d m : Nat} → Tree d m → Prop
  | 0, _, _ => True
  | _+1, m, .node π S T => (∀ x, Large D m (read (.node π S T) x)) ∧ Good D S ∧ Good D T

noncomputable def defects (D : Nat) : {d m : Nat} → Tree d m → Rat
  | 0, _, _ => 0
  | _+1, _, .node π S T => ind (Flaw D (.node π S T)) + (defects D S + defects D T)

theorem defects_nn (T : Tree d m) : 0 ≤ defects D T := by
  induction T with
  | leaf => exact Rat.le_refl
  | node π S T ihS ihT =>
    have := ind_nn (Flaw D (.node π S T))
    rw [defects]; grind

theorem no_defects (T : Tree d m) (h : defects D T < 1) : Good D T := by
  induction T with
  | leaf => simp [Good]
  | node π S T ihS ihT =>
    have hs := defects_nn (D:=D) S
    have ht := defects_nn (D:=D) T
    have hf := ind_nn (Flaw D (.node π S T))
    rw [defects] at h
    refine ⟨?_,ihS (by grind),ihT (by grind)⟩
    intro x
    exact Classical.byContradiction fun hx => by
      have hz : Flaw D (.node π S T) := ⟨x,hx⟩
      rw [ind_of hz] at h
      grind

noncomputable def descendants (D : Nat) : Tree (d+1) m → Rat
  | .node _ S T => defects D S + defects D T

theorem mean_descendants (D m d : Nat) :
    treeExp (descendants (d:=d) (m:=m) D) =
      2 * treeExp (fun T : Tree d m => defects D T) := by
  rw [treeExp]
  have h : 0<((fact (width (d+1) m)):Rat) := rat_natCast_pos (fact_pos _)
  simp only [descendants,treeExp_add,treeExp_const,sumListRat_const,perms_length]
  rw [Rat.div_def]; have hinv := Rat.mul_inv_cancel _ (by grind : ((fact (width (d+1) m)):Rat) ≠ 0)
  grind

theorem mean_defects (D m d : Nat) :
    expense D * treeExp (fun T : Tree d m => defects D T) + 1 ≤ expense d := by
  induction d with
  | zero => simp only [treeExp,defects,Rat.mul_zero,Rat.zero_add]; exact Rat.le_refl
  | succ d ih =>
    have he : ∀ T : Tree (d+1) m, defects D T = ind (Flaw D T) + descendants D T :=
      fun T => by cases T; rfl
    have hu := root_union D m (d+1)
    have hv : expense (d+1)=expense d * 2 := by
      rw [expense,expense,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat]
    simp only [he,treeExp_add,mean_descendants,hv]
    grind

/-- Existence of one valid simultaneous choice, by counting all defects. -/
theorem simultaneous (D m : Nat) : ∃ T : Tree D m, ValidTree T ∧ Good D T := by
  have h := mean_defects D m D
  have hf : treeExp (fun T : Tree D m => defects D T) < 1 := by
    exact Rat.not_le.mp fun hbad => by
      have := Rat.mul_le_mul_of_nonneg_left hbad (Rat.le_of_lt (expense_pos D))
      grind
  obtain ⟨T,hT,hl⟩ := exists_valid_of_treeExp_lt hf
  exact ⟨T,hT,no_defects T hl⟩

end Profiles
end VariableTree
