module

public import Lift.PairCounts

/-! # A rational bound under an exact split condition -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


variable {n : Nat}

def shapes (n k i : Nat) :=
  if 2*i ≤ k ∧ k ≤ n+i then choose n i * choose (n-i) (k-2*i) * 2^(k-2*i) else 0

theorem shape_sum (n k i : Nat) :
    sumListRat (fun x => ind (weight x=k ∧ reading x=i)) (allWords (2*n)) =
      (shapes n k i : Rat) := by
  have hs : ∀ x : Word (2*n), ind (weight x=k ∧ reading x=i) =
      if weight x == k then (if weight (leftHalf x) == i then (1:Rat) else 0) else 0 := by
    intro x
    by_cases h : weight x=k <;> simp [ind,reading,h]
  simp only [hs]
  rw [← sumListRat_filter_ind,sumListRat_ind_eq_countP]
  exact congrArg Nat.cast (words_split_count n k i)

def total (w : Binary) (n k i : Nat) :=
  (w false false)^(n+i-k) * (meanMixed w)^(k-2*i) * (w true true)^i

theorem split_total (w : Binary) (n k i : Nat) :
    sumListRat (fun x => pairs w x * ind (weight x=k ∧ reading x=i)) (allWords (2*n)) =
      total w n k i * (shapes n k i:Rat) := by
  rw [sum_symmetric w (fun s a => ind (s=k ∧ a=i)),← shape_sum,← sumListRat_smul]
  apply sumListRat_congr
  intro x _
  by_cases h : weight x=k ∧ reading x=i
  · have := mixed_eq x
    have := plain_eq x
    rw [balanced,show plainCount x=n+i-k by omega,show mixedCount x=k-2*i by omega,h.2,total]
  · rw [ind_not h,Rat.mul_zero,Rat.mul_zero]

def colors (x : Row n) :=
  choose (n-weight (bits x)) (occ x (false,true)) * choose (weight (bits x)) (occ x (true,true))

/-- A single uniform shuffle. -/
def mean (f : Shuffle n → Rat) := sumListRat f (perms n) / fact n

noncomputable def fixed (x : Row (2*n)) (w : Penalty) (i : Nat) :=
  mean (fun π => pairs w (x ∘ π) * ind (reading (bits (x ∘ π))=i))

theorem fixed_eq (x : Row (2*n)) (w : Penalty) (i : Nat) :
    fixed x w i =
      mean (fun π => pairs w (x ∘ π) *
        ind (weight (bits (x ∘ π))=weight (bits x) ∧ reading (bits (x ∘ π))=i)) := by
  have he : ∀ π ∈ perms (2*n), weight (bits (x ∘ π)) = weight (bits x) :=
    fun _ h => weight_comp_perm h (bits x)
  unfold fixed mean
  congr 1
  exact sumListRat_congr (fun π hp => by simp [he π hp])

theorem fixed_nn (x : Row (2*n)) {w : Penalty} (hw : ∀ a b, 0 ≤ w a b) (i : Nat) :
    0 ≤ fixed x w i := by
  rw [fixed,mean,Rat.div_def]
  exact rat_mul_nonneg (sum_zero_le _ _ fun _ => rat_mul_nonneg (pairs_nn hw _) (ind_nn _))
    (Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos (fact_pos _))))

/-- A two-by-two matrix controls the entire weighted probability
of an exact split. The factor involving counts is restored by two
binomial coefficients. -/
theorem color_bound (x : Row (2*n)) {t : Metric} (ht : ∀ c, 0 ≤ t c)
    {w : Penalty} (hw : ∀ a b, 0 ≤ w a b) (i : Nat) :
    (colors x:Rat) * cost t x * fixed x w i ≤
      transition n (weight (bits x)) i * total (matrix t w) n (weight (bits x)) i := by
  let k := weight (bits x)
  let f (y : Word (2*n)) := ind (weight y=k ∧ reading y=i)
  have h := dominate x ht (f:=fun y => pairs w y * f (bits y))
    (fun _ => rat_mul_nonneg (pairs_nn hw _) (ind_nn _))
  rw [marginal t w f] at h
  unfold f at h
  rw [split_total (matrix t w) n k i] at h
  have hh := Rat.mul_le_mul_of_nonneg_left h (nn (colors x))
  have hc : (mult x:Rat)*(colors x:Rat) =
      ((fact k * fact (2*n-k) : Nat):Rat) := by
    rw [← Rat.natCast_mul,colors,← Nat.mul_assoc]
    exact congrArg Nat.cast (cancel x)
  have htrans : transition n k i =
      ((fact k * fact (2*n-k) : Nat):Rat) * (shapes n k i:Rat) / fact (2*n) := rfl
  rw [fixed_eq,mean]
  change _ ≤ transition n k i * total (matrix t w) n k i
  rw [htrans,Rat.div_def,Rat.div_def]
  have hx := rat_mul_le_mul_of_nonneg_right hh
    (Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos (fact_pos (2*n)))))
  apply Rat.le_trans _ (Rat.le_trans hx _)
  · unfold k; grind
  · rw [← hc]; grind

end Sampling
end Profiles
end VariableTree
