module

public import Lift.Local

/-! # Paying for every distinct image by weighted preimages -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {d m j : Nat} {α β : Type}

def ValidTop : {j : Nat} → Top d m j → Prop
  | 0, _ => True
  | k+1, .fork π S T => π ∈ perms (width (d+k+1) m) ∧ ValidTop S ∧ ValidTop T

theorem front_mono {f g : Top d m j → Rat} (h : ∀ T, ValidTop T → f T ≤ g T) :
    frontExp f ≤ frontExp g := by
  induction j with
  | zero => exact h _ trivial
  | succ j ih =>
    rw [frontExp,frontExp]
    apply rat_div_le_div_of_pos_right _ (rat_natCast_pos (fact_pos _))
    apply sumListRat_mono
    intro π hp
    exact ih (fun S hs => ih fun T ht => h _ ⟨hp,hs,ht⟩)

theorem front_sum (f : α → Top d m j → Rat) (l : List α) :
    sumListRat (fun x => frontExp (f x)) l =
      frontExp (fun T => sumListRat (fun x => f x T) l) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [frontExp,Rat.div_def]
    conv => lhs; arg 1; ext; rw [Rat.mul_comm]
    rw [sumListRat_smul,sumListRat_swap,Rat.mul_comm]
    simp only [ih]

theorem num_sum_right (f : α → Rat) (l : List α) (c : Rat) :
    sumListRat (fun x => f x * c) l = sumListRat f l * c := by
  conv => lhs; arg 1; ext; rw [Rat.mul_comm]
  rw [sumListRat_smul,Rat.mul_comm]

/-- On each fibre the total mass is at least one. -/
def Covers (l : List α) (out : α → β) (f : α → Rat) : Prop :=
  ∀ x, 1 ≤ sumListRat (fun y => ind (out y=out x) * f y) l

theorem weighted_sum {l : List α} {out : α → β} {f g : α → Rat}
    (hc : Covers l out f) (hg : ∀ x, 0 ≤ g x)
    (he : ∀ x, sumListRat (fun y => ind (out y=out x) * g y) l = 1)
    (P : β → Prop) :
    sumListRat (fun x => ind (P (out x)) * g x) l ≤
      sumListRat (fun x => ind (P (out x)) * f x) l := by
  let F (x y : α) := ind (P (out x)) * g x * (ind (out y=out x) * f y)
  have hz : ∀ x, ind (P (out x)) * g x ≤ sumListRat (F x) l := by
    intro x
    unfold F; rw [sumListRat_smul]
    have h := Rat.mul_le_mul_of_nonneg_left (hc x) (rat_mul_nonneg (ind_nn (P (out x))) (hg x))
    rwa [Rat.mul_one] at h
  apply Rat.le_trans (sumListRat_mono (l:=l) (fun x _ => hz x))
  rw [sumListRat_swap]
  apply sumListRat_mono
  intro y _
  have hy : ∀ x, F x y = ind (P (out y))*f y * (ind (out x=out y)*g x) := by
    intro x; unfold F
    by_cases hx : out x=out y
    · rw [hx]; grind
    · rw [ind_not hx, ind_not (Ne.symm hx)]; grind
  rw [sumListRat_congr (fun x _ => hy x),sumListRat_smul,he,Rat.mul_one]
  exact Rat.le_refl

noncomputable def weighted (q : DataAt j)
    (f : Top d m j → Word (width (d+j) m) → Rat) : Rat :=
  frontExp (fun T => sumListRat (fun x => ind (counts T x=q)*f T x)
    (allWords (width (d+j) m)))

theorem images_le (q : DataAt j) {f : Top d m j → Word (width (d+j) m) → Rat}
    (hf : ∀ T, ValidTop T → Covers (allWords _) (outcome T) (f T)) :
    images d m q ≤ weighted q f := by
  unfold images weighted
  rw [front_sum (fun x T => ind (counts T x=q)*(copies T x)⁻¹)]
  apply front_mono
  intro T hv
  exact weighted_sum (g:=fun x => (copies T x)⁻¹) (hf T hv)
    (fun x => Rat.le_of_lt (Rat.inv_pos.mpr (copies_pos _ _))) (share_one T)
    (fun z => loads z=q)

end Profiles
end VariableTree
