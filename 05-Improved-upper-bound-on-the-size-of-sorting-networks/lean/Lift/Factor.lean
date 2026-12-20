module

public import Lift.Front

/-! # Conditional independence below a frontier -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {d j m : Nat}

theorem front_smul (b : Rat) (f : Top d m j → Rat) :
    frontExp (fun v => b * f v) = b * frontExp f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [frontExp,frontExp]
    simp only [ih,sumListRat_smul,Rat.div_def,Rat.mul_assoc]

/-- The order of the two independent integrations can be exchanged. -/
theorem exchange {a n : Nat} (f : Tree a n → Top d m j → Rat) :
    treeExp (fun S => frontExp (f S)) = frontExp (fun T => treeExp (fun S => f S T)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [frontExp]
    simp only [frontExp]
    conv =>
      lhs; arg 1; ext; rw [Rat.div_def,Rat.mul_comm]
    rw [treeExp_smul,treeExp_sumList,Rat.div_def,Rat.mul_comm _ (_ : Rat)⁻¹]
    simp only [ih]

/-- Retain the first j levels and integrate two children independently. -/
def Factor (d m j : Nat) (p : DataAt (d+j)) (x : Word (width (d+j) m)) : Prop :=
  ∀ f : Top d m j → Rat,
    treeExp (fun T : Tree (d+j) m => ind (read T x=p) * f (trunk d j T)) =
      suffixProb d m j p *
        frontExp (fun S => ind (counts S x=prefixData d j p) * f S)

theorem factor_two {p q : DataAt (d+j)} {x y : Word (width (d+j) m)}
    (hx : Factor d m j p x) (hy : Factor d m j q y) (f : Top d m j → Top d m j → Rat) :
    treeExp (fun S : Tree (d+j) m => treeExp (fun T : Tree (d+j) m =>
      ind (read S x=p) * ind (read T y=q) * f (trunk d j S) (trunk d j T))) =
    (suffixProb d m j p * suffixProb d m j q) *
      frontExp (fun S => frontExp (fun T =>
        ind (counts S x=prefixData d j p) * ind (counts T y=prefixData d j q) * f S T)) := by
  have h₁ : ∀ S : Tree (d+j) m, treeExp (fun T : Tree (d+j) m =>
      ind (read S x=p) * ind (read T y=q) * f (trunk d j S) (trunk d j T)) =
      suffixProb d m j q * (ind (read S x=p) *
        frontExp (fun T => ind (counts T y=prefixData d j q)*f (trunk d j S) T)) := by
    intro S
    simp only [Rat.mul_assoc]
    rw [treeExp_smul,hy (f (trunk d j S))]
    grind
  let g := fun S => frontExp (fun T => ind (counts T y=prefixData d j q)*f S T)
  rw [funext h₁,treeExp_smul,hx g]
  dsimp only [g]
  simp only [Rat.mul_assoc,front_smul]
  grind


/-- Only the counts at the frontier enter the continuation probabilities.
The multiplier f may depend on every permutation above that frontier. -/
theorem factorization (p : DataAt (d+j)) (x : Word (width (d+j) m)) :
    Factor d m j p x := by
  induction j with
  | zero =>
    intro f
    simp only [suffixProb,prefixData,trunk,frontExp,counts_base,Panel.leaf.injEq]
    conv => lhs; arg 1; ext; rw [Rat.mul_comm]
    rw [treeExp_smul,profile_prob]
    grind
  | succ j ih =>
    intro f
    cases p with
    | fork a b =>
      rw [treeExp,frontExp,suffixProb,prefixData]
      simp only [read_fork,trunk,counts_fork,ind_fork]
      let W := width (d+j+1) m
      have he := fun (π : Fin W → Fin W) => factor_two
        (ih a (leftHalf (x ∘ π))) (ih b (rightHalf (x ∘ π)))
        (fun S T => f (.fork π S T))
      erw [sumListRat_congr (fun π _ => he π),sumListRat_smul,Rat.div_def,Rat.div_def,Rat.mul_assoc]
      rfl

end Profiles
end VariableTree
