module

public import Lift.Profile

/-! # The probability of a prescribed profile -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {d m n : Nat}

/-- Each word with k ones has k! (n-k)! permutations of its labels. -/
def transition (M k i : Nat) : Rat :=
  let count := if 2*i ≤ k ∧ k ≤ M+i then
    choose M i * choose (M-i) (k-2*i) * 2^(k-2*i) else 0
  (fact k * fact (2*M-k) : Nat) * (count:Rat) / fact (2*M)

def chance (m : Nat) : {d : Nat} → DataAt d → Rat
  | 0, _ => 1
  | d+1, .fork a b => transition (width d m) (load a+load b) (load a) * (chance m a * chance m b)

theorem trans_ind (x : Word (2*n)) (i : Nat) :
    sumListRat (fun π => ind (weight (leftHalf (x ∘ π)) = i)) (perms (2*n)) /
      fact (2*n) = transition n (weight x) i := by
  have hi : ∀ y : Word (2*n), ind (weight (leftHalf y) = i) =
      if weight (leftHalf y) == i then 1 else 0 := by
    intro y; simp [ind]
  simp only [hi]
  have e := perms_sum_eq_words x (fun y => if weight (leftHalf y) == i then (1:Rat) else 0)
  rw [e,sumListRat_ind_eq_countP,words_split_count]; rfl

theorem split_ind (x : Word (2*n)) (i j : Nat)
    {π : Fin (2*n) → Fin (2*n)} (hp : π ∈ perms (2*n)) :
    ind (weight (leftHalf (x ∘ π))=i)*ind (weight (rightHalf (x ∘ π))=j) =
    ind (weight x=i+j) * ind (weight (leftHalf (x ∘ π))=i) := by
  have h := weight_leftHalf_add_rightHalf (x ∘ π)
  rw [weight_comp_perm hp] at h
  rw [← ind_and, ← ind_and]; congr 1; exact propext (by omega)

theorem exp_pair (S T : Tree d m → Rat) :
    treeExp (fun l => treeExp (fun r => S l * T r)) = treeExp S * treeExp T := by
  simp only [treeExp_smul]
  conv => lhs; arg 1; ext; rw [Rat.mul_comm]
  rw [treeExp_smul,Rat.mul_comm]

theorem trans_two (x : Word (2*n)) (i j : Nat) (a b : Rat) :
    sumListRat (fun π => ind (weight (leftHalf (x ∘ π))=i)*a*
      (ind (weight (rightHalf (x ∘ π))=j)*b)) (perms (2*n)) / fact (2*n) =
    ind (weight x=i+j) * (transition n (i+j) i * (a*b)) := by
  have hh : ∀ π ∈ perms (2*n),
      ind (weight (leftHalf (x ∘ π))=i)*a*(ind (weight (rightHalf (x ∘ π))=j)*b) =
      (ind (weight x=i+j)*(a*b)) * ind (weight (leftHalf (x ∘ π))=i) := by
    intro π hπ
    have he := split_ind x i j hπ
    grind
  rw [sumListRat_congr hh,sumListRat_smul,Rat.div_def, Rat.mul_assoc,← Rat.div_def,trans_ind]
  by_cases he : weight x=i+j
  · rw [he]; grind
  · simp only [ind_not he,Rat.zero_mul]

theorem profile_prob (x : Word (width d m)) (p : DataAt d) :
    treeExp (fun T : Tree d m => ind (read T x=p)) =
    ind (weight x=load p) * chance m p := by
  induction p with
  | leaf k =>
    rw [treeExp,read_leaf,Panel.leaf.injEq,load,chance,Rat.mul_one]
  | @fork d a b ih₀ ih₁ =>
    rw [treeExp,chance,load]
    let f (π : Fin (width (d+1) m) → Fin (width (d+1) m)) (l : Tree d m) :=
      ind (read l (leftHalf (x ∘ π))=a)
    let g (π : Fin (width (d+1) m) → Fin (width (d+1) m)) (r : Tree d m) :=
      ind (read r (rightHalf (x ∘ π))=b)
    have hf : ∀ π, treeExp (fun l => treeExp (fun r => f π l * g π r)) =
        ind (weight (leftHalf (x ∘ π))=load a)*chance m a*
          (ind (weight (rightHalf (x ∘ π))=load b)*chance m b) := by
      intro π
      rw [exp_pair (f π) (g π)]
      unfold f g; rw [ih₀,ih₁]
    simp only [read_fork,ind_fork]
    rw [sumListRat_congr (fun π _ => hf π)]
    exact trans_two (n:=width d m) x (load a) (load b) _ _

end Profiles
end VariableTree
