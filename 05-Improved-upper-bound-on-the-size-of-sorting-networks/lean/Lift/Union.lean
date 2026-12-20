module

public import Lift.Images

/-! # The profile bound at one root -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {m d D : Nat}

/-- A numerical quantity using at most three layers of permutations. -/
noncomputable def risk (m : Nat) : {d : Nat} → DataAt d → Rat
  | 0, p => exposure 0 m 0 p
  | 1, p => exposure 0 m 1 p
  | 2, p => exposure 0 m 2 p
  | d+3, p => exposure d m 3 p

theorem risk_bound (p : DataAt d) :
    treeExp (fun T : Tree d m => ind (seen p T)) ≤ risk m p := by
  match d with
  | 0 => exact image_bound (d:=0) (j:=0) p
  | 1 => exact image_bound (d:=0) (j:=1) p
  | 2 => exact image_bound (d:=0) (j:=2) p
  | d+3 => exact image_bound (d:=d) (j:=3) p

def expense (D : Nat) : Rat := ((2^D : Nat):Rat)
def size (m d : Nat) : Rat := (((m+1)^(2^d):Nat):Rat)

theorem expense_pos (D : Nat) : 0<expense D := rat_natCast_pos (Nat.pow_pos (by decide))
theorem size_pos (m d : Nat) : 0<size m d := rat_natCast_pos (Nat.pow_pos (by omega))

/-- A profile needs to be priced only above this numerical threshold. -/
def Large (D m : Nat) (p : DataAt d) : Prop :=
  1 ≤ size m d * (expense D * risk m p)

def Flaw (D : Nat) (T : Tree d m) : Prop := ∃ x, ¬ Large D m (read T x)
noncomputable def mark (D : Nat) (p : DataAt d) (T : Tree d m) :=
  ind (seen p T ∧ ¬Large D m p)

theorem mark_sum (T : Tree d m) :
    ind (Flaw D T) ≤ sumListRat (fun p => mark D p T) (panels m d) := by
  have h : ∀ p, 0 ≤ mark D p T := fun p => ind_nn _
  by_cases hf : Flaw D T
  · rw [ind_of hf]
    obtain ⟨x,hx⟩ := hf
    have hm : mark D (read T x) T = 1 := ind_of ⟨⟨x,rfl⟩,hx⟩
    rw [← hm]
    exact sum_single _ (read_mem T x) h
  · rw [ind_not hf]; exact sum_zero_le _ _ h

theorem mark_small (p : DataAt d) :
    size m d * (expense D * treeExp (fun T : Tree d m => mark D p T)) ≤ 1 := by
  by_cases h : Large D m p
  · have he : ∀ T : Tree d m, mark D p T = 0 := fun _ => ind_not (fun z => z.2 h)
    simp only [he,treeExp_const,Rat.mul_zero]; decide
  · have he : ∀ T : Tree d m, mark D p T = ind (seen p T) := by
      intro T; simp [mark,h]
    simp only [he]
    apply Rat.le_trans _ (Rat.le_of_lt (Rat.not_le.mp h))
    exact Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left (risk_bound p) (Rat.le_of_lt (expense_pos _)))
      (Rat.le_of_lt (size_pos _ _))

theorem root_union (D m d : Nat) :
    expense D * treeExp (fun T : Tree d m => ind (Flaw D T)) ≤ 1 := by
  apply Rat.le_of_mul_le_mul_left _ (size_pos m d)
  have h := treeExp_mono (d:=d) (m:=m) (fun T _ => mark_sum (D:=D) T)
  rw [treeExp_sumList] at h
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (expense_pos D))) (Rat.le_of_lt (size_pos m d)))
  rw [← sumListRat_smul,← sumListRat_smul]
  have hl := sumListRat_const (1:Rat) (panels m d)
  rw [count_panels] at hl
  rw [show size m d * 1 = sumListRat (fun _ => (1:Rat)) (panels m d) from hl.symm]
  exact sumListRat_mono (fun p _ => mark_small p)

end Profiles
end VariableTree
