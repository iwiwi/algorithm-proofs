module

public import Lift.Avoid

/-! # Evaluation of the third-layer indicators -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


variable {n k i : Nat}

def paint (lo x hi : Word n) := pack x (fun i => if x i then !lo i else hi i)
def targets (x hi : Word n) := weight (fun i => !x i && hi i)
def sources (lo x : Word n) := weight (fun i => !lo i && x i)

theorem occ_targets (lo x hi : Word n) : occ (paint lo x hi) (false,true) = targets x hi := by
  unfold occ targets; congr 1; funext j; unfold paint pack; dsimp only
  cases x j <;> cases hi j <;> cases lo j <;> decide

theorem occ_sources (lo x hi : Word n) : occ (paint lo x hi) (true,true) = sources lo x := by
  unfold occ sources; congr 1; funext j; unfold paint pack; dsimp only
  cases x j <;> cases hi j <;> cases lo j <;> decide

theorem targets_le (x hi : Word n) : targets x hi ≤ n-weight x :=
  (occ_targets x x hi) ▸ zero_count (paint x x hi)

theorem sources_le (lo x : Word n) : sources lo x ≤ weight x :=
  (occ_sources lo x x) ▸ one_count (paint lo x x)

theorem target_full (x : Word n) : targets x (fullWord n) = n-weight x := by
  simp only [targets,fullWord,Bool.and_true]; have := complement x; omega

theorem source_full (x : Word n) : sources (zeroWord n) x = weight x := by
  simp [sources,zeroWord]

theorem forbids (x : Row (2*n)) :
    pairs avoid x = ind (∀ i : Fin n, ¬(x (aPos i)=(false,true) ∧ x (bPos i)=(true,true))) := by
  induction n with
  | zero =>
    have h : ∀ i : Fin 0, ¬(x (aPos i)=(false,true) ∧ x (bPos i)=(true,true)) :=
      fun i => Fin.elim0 i
    rw [pairs,ind_of h]
  | succ n ih =>
    let P (i : Fin (n+1)) := ¬(x (aPos i)=(false,true) ∧ x (bPos i)=(true,true))
    have he : (∀ i, P i) ↔ (∀ i : Fin n, P i.castSucc) ∧ P (Fin.last n) := by
      constructor
      · intro h; exact ⟨fun i => h _,h _⟩
      · rintro ⟨h,g⟩ i
        by_cases hi : i.val<n
        · exact h ⟨_,hi⟩
        · rw [show i=Fin.last n by apply Fin.ext; simp; omega]; exact g
    have ha : avoid (penultimate x) (lastSlot x) = ind (P (Fin.last n)) := by
      unfold avoid
      by_cases hc : penultimate x=(false,true) ∧ lastSlot x=(true,true)
      · rw [ite_eq_left hc,ind_not (fun hp => hp hc)]
      · rw [ite_eq_right hc,ind_of (show P (Fin.last n) from hc)]
    rw [pairs,ih,ha,show (∀ i : Fin (n+1), ¬(x (aPos i)=(false,true) ∧
      x (bPos i)=(true,true))) = _ from propext he,ind_and]
    rfl

theorem pair_indicator (lo x hi : Word (2*n)) (π : Shuffle (2*n)) :
    pairs avoid (paint lo x hi ∘ π) = ind (Blocked π lo x hi) := by
  rw [forbids,Blocked]
  congr 1
  apply propext; apply forall_congr'
  intro j
  unfold first second paint pack
  simp only [Function.comp_apply]
  generalize x (π (aPos j)) = a
  generalize x (π (bPos j)) = b
  cases a <;> cases b <;> simp <;> grind

theorem reading_sum {x : Word (2*n)} {π : Shuffle (2*n)}
    (hp : π ∈ perms (2*n)) (hi : weight x=i+k) :
    (weight (leftHalf (x ∘ π))=i ∧ weight (rightHalf (x ∘ π))=k) ↔ reading (x ∘ π)=i := by
  have h := weight_leftHalf_add_rightHalf (x ∘ π)
  rw [weight_comp_perm hp] at h
  unfold reading; omega

noncomputable def finalCost (lo x hi : Word (2*n)) (i k : Nat) :=
  mean (fun π => ind (weight (leftHalf (x ∘ π))=i ∧ weight (rightHalf (x ∘ π))=k) *
    ind (Blocked π lo x hi))

theorem final_eq (lo x hi : Word (2*n)) (hx : weight x=i+k) :
    finalCost lo x hi i k = fixed (paint lo x hi) avoid i := by
  rw [finalCost,fixed,mean,mean]
  congr 1
  apply sumListRat_congr
  intro π hp
  rw [pair_indicator,propext (reading_sum hp hx),Rat.mul_comm]; rfl

theorem final_for_zeros (lo x hi : Word (2*n)) (hx : weight x=i+k) (hl : Legal n (i+k) i) :
    finalCost lo x hi i k ≤ ordinary n (i+k) i *
      (zeroGain n (i+k) i (sources lo x))^(targets x hi) := by
  have he : weight (bits (paint lo x hi)) = i+k := hx
  have h := avoid_zeros (paint lo x hi) (he.symm ▸ hl : Legal n (weight (bits (paint lo x hi))) i)
  rw [he,occ_targets,occ_sources] at h
  rw [final_eq _ _ _ hx]; exact h

theorem final_for_ones (lo x hi : Word (2*n)) (hx : weight x=i+k) (hl : Legal n (i+k) i) :
    finalCost lo x hi i k ≤ ordinary n (i+k) i *
      (oneGain n (i+k) i (targets x hi))^(sources lo x) := by
  have he : weight (bits (paint lo x hi)) = i+k := hx
  have h := avoid_ones (paint lo x hi) (he.symm ▸ hl : Legal n (weight (bits (paint lo x hi))) i)
  rw [he,occ_targets,occ_sources] at h
  rw [final_eq _ _ _ hx]; exact h

end Sampling
end Profiles
end VariableTree
