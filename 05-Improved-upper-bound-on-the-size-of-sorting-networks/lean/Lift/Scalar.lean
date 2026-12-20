module

public import Lift.Separate

/-! # An explicit scalar majorant with no permutation sums -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


variable {d m j n : Nat}

def root (M L H : Nat) := transition M (L+H) L * (expense (H-L))⁻¹

def gain (d m : Nat) : {j : Nat} → DataAt j → Rat
  | 0, _ => 1
  | 1, .fork p q => root (width d m) (load p) (load q)
  | j+2, .fork (.fork a b) (.fork c e) =>
    let L := load a + load b
    let H := load c + load e
    root (2*width (d+j) m) L H * (lowSide d m a b (H-L) * highSide d m c e (H-L))

noncomputable def scalar : Bound := by
  classical
  exact fun d m {j} p => if feasible d m p then
    ((choose (width (d+j) m) (load p)):Rat) * gain d m p else 0

theorem count_mixed (x : Word (2*n)) : mixedCount x =
    weight (rightHalf x) - weight (leftHalf x) := by
  have h := mixed_eq x; unfold reading at h
  have := weight_leftHalf_add_rightHalf x
  omega

theorem discount_split {x : Word (2*n)} {a b : Nat}
    (hl : weight (leftHalf x) = a) (hh : weight (rightHalf x)=b) :
    discount (mixed x) = (expense (b-a))⁻¹ := by
  change (expense (mixedCount x))⁻¹=_
  rw [count_mixed,hl,hh]

theorem select_mean (x : Word (2*n)) (L H : Nat) (hx : weight x=L+H)
    (c : Rat) (f : Shuffle (2*n) → Rat)
    (h₀ : ∀ π ∈ perms (2*n), weight (leftHalf (x ∘ π)) ≠ L → f π=0)
    (h₁ : ∀ π ∈ perms (2*n), weight (leftHalf (x ∘ π))=L →
      weight (rightHalf (x ∘ π))=H → f π ≤ discount (mixed (x ∘ π))*c) :
    mean f ≤ root n L H * c := by
  have hh : mean f ≤ mean (fun π => ((expense (H-L))⁻¹*c) *
      ind (weight (leftHalf (x ∘ π))=L)) := by
    apply mean_le; intro π hp
    by_cases hl : weight (leftHalf (x ∘ π))=L
    · have hr := ((reading_sum hp hx).mpr hl).2
      rw [ind_of hl,Rat.mul_one,← discount_split hl hr]
      exact h₁ π hp hl hr
    · rw [ind_not hl,Rat.mul_zero,h₀ π hp hl]; exact Rat.le_refl
  apply Rat.le_trans hh
  rw [mean_smul,mean,trans_ind,hx,root]; grind

theorem priced_one (x : Word (2*width d m)) (L H : Nat) (hx : weight x=L+H) :
    priced d m (.fork (.leaf L) (.leaf H)) x ≤ root (width d m) L H := by
  let f := fun π : Shuffle (2*width d m) =>
    ind (weight (leftHalf (x ∘ π))=L ∧ weight (rightHalf (x ∘ π))=H) *
      discount (mixed (x ∘ π))
  have he : priced d m (.fork (.leaf L) (.leaf H)) x = mean f := by
    erw [priced,front_fork]
    apply mean_eq
    intro π _
    simp only [frontExp]
    erw [counts_fork,counts_base,counts_base,Panel.fork.injEq,Panel.leaf.injEq,Panel.leaf.injEq]; rfl
  rw [he,← Rat.mul_one (root _ _ _)]
  apply select_mean x L H hx
  · intro π _ hl
    unfold f
    rw [ind_not (fun h => hl h.1),Rat.zero_mul]
  · intro π _ hl hr
    unfold f
    rw [ind_of ⟨hl,hr⟩,Rat.one_mul,Rat.mul_one]; exact Rat.le_refl

theorem priced_multi (a b c e : DataAt j) (hj : j ≤ 1)
    (hl : feasible d m (.fork a b)) (hr : feasible d m (.fork c e))
    (x : Word (2*(2*width (d+j) m))) (hx : weight x = load a+load b+(load c+load e)) :
    priced d m (.fork (.fork a b) (.fork c e)) x ≤
      gain d m (.fork (.fork a b) (.fork c e)) := by
  rw [separate,gain]
  apply select_mean x _ _ hx
  · intro π _ h
    dsimp only [run]
    rw [below_zero _ _ _ _ h,Rat.zero_mul,Rat.mul_zero]
  · intro π _ ha hb
    dsimp only [run]
    apply Rat.mul_le_mul_of_nonneg_left _ (discount_nn _)
    have hu := low_side hl hj _ _ (ordered _) ha
    have hv := high_side hr hj _ _ (ordered _) hb
    rw [hb,ha] at hu hv
    exact cap_mul hu hv (below_nn _ _ _ _) (above_nn _ _ _ _)

theorem priced_bound {p : DataAt j} (hp : feasible d m p) (hj : j ≤ 3)
    (x : Word (width (d+j) m)) :
    priced d m p x ≤ ind (weight x=load p)*gain d m p := by
  by_cases hx : weight x=load p
  · rw [ind_of hx,Rat.one_mul]
    match j,p with
    | 0,.leaf k =>
      change ind (Panel.leaf (weight x)=Panel.leaf k)*1 ≤ 1
      rw [Rat.mul_one]; exact ind_le _
    | 1,.fork (.leaf L) (.leaf H) => exact priced_one _ _ _ hx
    | j+2,.fork (.fork a b) (.fork c e) =>
      exact priced_multi _ _ _ _ (by omega) hp.1 hp.2.1 _ hx
  · rw [priced_zero x (fun h => hx h.2),ind_not hx,Rat.zero_mul]; exact Rat.le_refl

theorem discounted_eq (p : DataAt j) :
    discounted d m p =
      sumListRat (fun x => priced d m p x) (allWords (width (d+j) m)) := by
  unfold discounted weighted priced
  rw [front_sum (fun x T => ind (counts T x=p)*mass T x)]

theorem population (n k : Nat) :
    sumListRat (fun x => ind (weight x=k)) (allWords n) = (choose n k:Rat) := by
  have h := sumListRat_const (1:Rat) (wordsOfWeight n k)
  rw [wordsOfWeight_length,Rat.mul_one] at h
  rw [wordsOfWeight,sumListRat_filter_ind] at h
  rw [← h]
  exact sumListRat_congr (fun x _ => by simp [ind])

theorem scalar_bound {p : DataAt j} (hj : j ≤ 3) : discounted d m p ≤ scalar d m p := by
  rw [discounted_eq,scalar]
  split
  · rename_i hp
    apply Rat.le_trans (sumListRat_mono (fun x _ => priced_bound hp hj x))
    rw [num_sum_right,population]; exact Rat.le_refl
  · rename_i hp
    rw [sumListRat_congr (g:=fun _ => 0) (fun x _ => priced_zero x (fun h => hp h.1)),
      sumListRat_const,Rat.mul_zero]
    exact Rat.le_refl

theorem scalar_majorant : Majorant scalar :=
  fun hj q hq => Rat.le_trans (discounted_majorant hj q hq) (scalar_bound hj)

open ReserveLiftRate

/-- The only remaining hypothesis is a finite local test on up to
eight counts, two integer charges and one of five histories.
All wiring and stopping choices are conclusions. -/
theorem upper_of_scalar (h : LocalPrices scalar R0) :
    ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ∃ net : List (Nat × Nat),
      IsSortingNet n net ∧
      ∀ m : Nat, n ≤ 2^m → 100*net.length ≤ 667*n*m + C*n :=
  upper_of_criterion (criterion_of_local scalar_majorant h)

end Sampling
end Profiles
end VariableTree
