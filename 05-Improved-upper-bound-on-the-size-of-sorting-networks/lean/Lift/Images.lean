module

public import Lift.Factor

/-! # The number of distinct images at the frontier -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {d j m : Nat}

theorem sum_zero_le {α : Type} (f : α → Rat) (l : List α) (h : ∀ a, 0≤f a) :
    0 ≤ sumListRat f l := by
  have e := sumListRat_mono (l:=l) (f:=fun _ => 0) (g:=f) (fun a _ => h a)
  rwa [sumListRat_const,Rat.mul_zero] at e

theorem sum_single {α : Type} (f : α → Rat) {l : List α} {x : α}
    (hx : x ∈ l) (h : ∀ a, 0≤f a) : f x ≤ sumListRat f l := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [sumListRat]
    cases hx with
    | head => have := sum_zero_le f l h; grind
    | tail _ ha => have := ih ha; have := h a; grind

noncomputable def copies (T : Top d m j) (x : Word (width (d+j) m)) : Rat :=
  sumListRat (fun y => ind (outcome T y = outcome T x)) (allWords (width (d+j) m))

theorem copies_pos (T : Top d m j) (x : Word (width (d+j) m)) : 0 < copies T x := by
  have h := sum_single (fun y => ind (outcome T y = outcome T x))
    (mem_allWords x) (fun _ => ind_nn _)
  rw [ind_of rfl] at h
  unfold copies
  grind

/-- Equal fractions of one unit are assigned to all preimages of an image. -/
theorem share_one (T : Top d m j) (x : Word (width (d+j) m)) :
    sumListRat (fun y => ind (outcome T y=outcome T x) * (copies T y)⁻¹)
      (allWords (width (d+j) m)) = 1 := by
  have he : ∀ y, ind (outcome T y=outcome T x) * (copies T y)⁻¹ =
      (copies T x)⁻¹ * ind (outcome T y=outcome T x) := by
    intro y; by_cases h : outcome T y=outcome T x
    · rw [show copies T y=copies T x by unfold copies; rw [h],Rat.mul_comm]
    · rw [ind_not h,Rat.zero_mul,Rat.mul_zero]
  rw [sumListRat_congr (fun y _ => he y),sumListRat_smul]
  exact Rat.inv_mul_cancel _ (by have := copies_pos T x; grind)

/-- Expected number of image words with the specified block counts.
This uses only j layers, where in the main application j is at most 3. -/
noncomputable def images (d m : Nat) (q : DataAt j) : Rat :=
  sumListRat (fun x => frontExp (fun T : Top d m j =>
    ind (counts T x=q) * (copies T x)⁻¹)) (allWords (width (d+j) m))

def seen (p : DataAt d) (T : Tree d m) : Prop := ∃ x, read T x=p

theorem seen_le (T : Tree (d+j) m) (p : DataAt (d+j)) :
    ind (seen p T) ≤
      sumListRat (fun x => ind (read T x=p) * (copies (trunk d j T) x)⁻¹)
        (allWords (width (d+j) m)) := by
  by_cases hp : seen p T
  · rw [ind_of hp]
    obtain ⟨y,hy⟩ := hp
    rw [← share_one (trunk d j T) y]
    apply sumListRat_mono
    intro x _
    refine rat_mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt (Rat.inv_pos.mpr (copies_pos _ _)))
    by_cases h : outcome (trunk d j T) x=outcome (trunk d j T) y
    · have he : read T x = p := (congrArg loads (same_image T x y h)).trans hy
      rw [ind_of he]; exact ind_le _
    · rw [ind_not h]; exact ind_nn _
  · rw [ind_not hp]
    exact sum_zero_le _ _ fun _ =>
      rat_mul_nonneg (ind_nn _) (Rat.le_of_lt (Rat.inv_pos.mpr (copies_pos _ _)))

noncomputable def exposure (d m j : Nat) (p : DataAt (d+j)) :=
  suffixProb d m j p * images d m (prefixData d j p)

theorem image_bound (p : DataAt (d+j)) :
    treeExp (fun T : Tree (d+j) m => ind (seen p T)) ≤ exposure d m j p := by
  apply Rat.le_trans (treeExp_mono (fun T _ => seen_le (d:=d) (j:=j) T p))
  unfold exposure images
  rw [treeExp_sumList,← sumListRat_smul]
  apply (show ∀ {a b : Rat}, a = b → a ≤ b from fun {a b} h => h ▸ Rat.le_refl)
  apply sumListRat_congr
  intro x _
  exact (factorization p x) (fun T => (copies T x)⁻¹)

end Profiles
end VariableTree
