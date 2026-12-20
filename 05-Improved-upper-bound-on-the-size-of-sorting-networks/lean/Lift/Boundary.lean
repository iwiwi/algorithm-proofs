module

public import Lift.Bill

/-! # A bounded test at the three-layer boundary -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {d j m D : Nat}

theorem front_nn (f : Top d m j → Rat) (h : ∀ T, 0 ≤ f T) : 0 ≤ frontExp f := by
  induction j with
  | zero => exact h _
  | succ j ih =>
    rw [frontExp,Rat.div_def]
    exact rat_mul_nonneg (sum_zero_le _ _ (fun _ =>
      ih _ (fun _ => ih _ (fun _ => h _))))
      (Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos (fact_pos _))))

theorem images_nn (d m : Nat) (q : DataAt j) : 0 ≤ images d m q :=
  sum_zero_le _ _ fun _ => front_nn _ fun _ =>
    rat_mul_nonneg (ind_nn _) (Rat.le_of_lt (Rat.inv_pos.mpr (copies_pos _ _)))

theorem suffix_nn (p : DataAt (d+j)) : 0 ≤ suffixProb d m j p := by
  induction j with
  | zero => exact chance_nn _ _
  | succ j ih => cases p with | fork a b => exact rat_mul_nonneg (ih a) (ih b)

theorem prefix_load (p : DataAt (d+j)) : load (prefixData d j p) = load p := by
  induction j with
  | zero => rfl
  | succ j ih =>
    cases p with | fork a b => rw [prefixData,load,load,ih,ih]

theorem width_shift (d m j : Nat) : width j (width d m) = width (d+j) m := by
  induction j with
  | zero => rfl
  | succ j ih => rw [width,ih,Nat.add_succ,width]

theorem prefix_mem {p : DataAt (d+j)} (h : p ∈ panels m (d+j)) :
    prefixData d j p ∈ panels (width d m) j := by
  induction j with
  | zero =>
    have hb : ∀ {k : Nat} {q : DataAt k}, q ∈ panels m k → load q ≤ width k m := by
      intro k q hq
      induction q with
      | leaf x =>
        simp [panels] at hq
        exact Nat.le_of_lt_succ hq
      | @fork k a b ih₀ ih₁ =>
        simp [panels] at hq
        have := ih₀ hq.1
        have := ih₁ hq.2
        rw [load,width]; omega
    rw [prefixData,panels]
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (hb h)),rfl⟩
  | succ j ih =>
    cases p with
    | fork a b =>
      simp [panels] at h
      rw [prefixData,panels]
      exact List.mem_flatMap.mpr ⟨_,ih h.1,List.mem_map.mpr ⟨_,ih h.2,rfl⟩⟩

def inflated (d m : Nat) (q : DataAt j) : Rat :=
  expense (bill (width d m) q) * (factor m d:Rat)^(2^j)

theorem bill_trunc (p : DataAt (d+j)) :
    expense (bill m p) * suffixProb d m j p ≤ inflated d m (prefixData d j p) := by
  induction j with
  | zero =>
    simp only [inflated,prefixData,bill,expense,suffixProb,Nat.pow_zero,Rat.natCast_ofNat,
      Rat.one_mul,Rat.pow_one]
    exact bill_cap _ _
  | succ j ih =>
    cases p with
    | fork a b =>
      have ha := ih a
      have hb := ih b
      have hx := cap_mul ha hb
        (rat_mul_nonneg (Rat.le_of_lt (expense_pos _)) (suffix_nn a))
        (rat_mul_nonneg (Rat.le_of_lt (expense_pos _)) (suffix_nn b))
      have ht := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt
        (expense_pos (ticket (width (d+j) m) (load a+load b) (load a))))
      simp only [inflated] at ht ⊢
      rw [prefixData,bill,bill,width_shift,prefix_load,prefix_load,suffixProb]
      simp only [expense_add,Nat.pow_succ 2 j,Nat.mul_two,power_sum]
      grind

/-- A bound on image multiplicities, averaged over the top j layers.
The default function images itself suffices. -/
abbrev Bound := (d m : Nat) → {j : Nat} → DataAt j → Rat
def Majorant (F : Bound) : Prop :=
  ∀ {d m j : Nat}, j ≤ 3 → ∀ q ∈ panels (width d m) j, images d m q ≤ F d m q

/-- The argument t is an integer charge for the full profile. The
remaining terms are determined by the frontier counts alone. -/
def Test (F : Bound) (D m d : Nat) (q : DataAt j) (t : Nat) : Prop :=
  expense t ≤ size m (d+j) * (expense D * (inflated d m q * F d m q))

theorem trunc_test {F : Bound} (hf : Majorant F) (hj : j ≤ 3)
    {p : DataAt (d+j)} (hp : p ∈ panels m (d+j))
    (he : 1 ≤ size m (d+j) * (expense D * exposure d m j p)) :
    Test F D m d (prefixData d j p) (bill m p) := by
  have hc := Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt (expense_pos (bill m p)))
  rw [Rat.mul_one,exposure] at hc
  refine Rat.le_trans hc ?_
  have h := cap_mul (bill_trunc (d:=d) (m:=m) (j:=j) p) (hf hj _ (prefix_mem hp))
    (rat_mul_nonneg (Rat.le_of_lt (expense_pos _)) (suffix_nn _)) (images_nn _ _ _)
  have e := Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (expense_pos D)))
    (Rat.le_of_lt (size_pos m (d+j)))
  apply Rat.le_trans _ e; grind

end Profiles
end VariableTree
