module

public import Lift.Colors

/-! # Dominating sums over fixed color counts -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


variable {n : Nat}

def alphabet : List Color := [(false,false),(false,true),(true,false),(true,true)]

def rows : (n : Nat) → List (Row n)
  | 0 => [Fin.elim0]
  | n+1 => (rows n).flatMap fun x => alphabet.map (push x)

theorem in_rows (x : Row n) : x ∈ rows n := by
  induction n with
  | zero =>
    have : x=Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [rows,this]; exact .head _
  | succ n ih =>
    have ha : ∀ c : Color, c ∈ alphabet := by
      rintro ⟨a,b⟩; cases a <;> cases b <;> decide
    rw [rows]
    exact List.mem_flatMap.mpr ⟨_,ih (front x),List.mem_map.mpr ⟨_,ha _,push_eq _⟩⟩

def cost (t : Metric) (x : Row n) :=
  (t (false,false))^(occ x (false,false)) * (t (false,true))^(occ x (false,true)) *
    (t (true,false))^(occ x (true,false)) * (t (true,true))^(occ x (true,true))

theorem cost_nn {t : Metric} (ht : ∀ c, 0 ≤ t c) (x : Row n) : 0 ≤ cost t x :=
  rat_mul_nonneg (rat_mul_nonneg (rat_mul_nonneg (Rat.pow_nonneg (ht _))
    (Rat.pow_nonneg (ht _))) (Rat.pow_nonneg (ht _))) (Rat.pow_nonneg (ht _))

theorem cost_comp (x : Row n) (t : Metric) {π : Shuffle n} (h : π ∈ perms n) :
    cost t (x ∘ π)=cost t x := by simp only [cost,occ_comp _ _ h]

theorem cost_push (x : Row n) (t : Metric) (c : Color) :
    cost t (push x c) = cost t x * t c := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [cost,occ_push,beq_iff_eq,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
      and_true,and_false,↓reduceIte,Nat.add_zero,Rat.pow_succ] <;> grind

theorem dominate_base (x : Row n) (f : Row n → Rat) (h : ∀ y, 0 ≤ f y) :
    sumListRat (fun π => f (x ∘ π)) (perms n) ≤
      (mult x:Rat) * sumListRat f (rows n) := by
  have ha : ∀ π, f (x ∘ π) ≤ sumListRat (fun y => ind (x ∘ π=y) * f y) (rows n) := by
    intro π
    apply Rat.le_trans _ (sum_single _ (in_rows (x ∘ π))
      (fun y => rat_mul_nonneg (ind_nn _) (h y)))
    rw [ind_of rfl,Rat.one_mul]; exact Rat.le_refl
  apply Rat.le_trans (sumListRat_mono (fun π _ => ha π))
  rw [sumListRat_swap,← sumListRat_smul]
  apply sumListRat_mono
  intro y _
  rw [num_sum_right]
  exact rat_mul_le_mul_of_nonneg_right (hits_le _ _) (h _)

/-- Relax all four color counts at once. No stochastic independence
of the marks on the actual input is assumed. -/
theorem dominate (x : Row n) {t : Metric} (ht : ∀ c, 0 ≤ t c)
    {f : Row n → Rat} (hf : ∀ y, 0 ≤ f y) :
    cost t x * sumListRat (fun π => f (x ∘ π)) (perms n) ≤
      (mult x:Rat) * sumListRat (fun y => cost t y * f y) (rows n) := by
  rw [← sumListRat_smul]
  apply Rat.le_trans _ (dominate_base x _ (fun y => rat_mul_nonneg (cost_nn ht y) (hf _)))
  apply sumListRat_mono
  intro π hp; rw [cost_comp _ _ hp]; exact Rat.le_refl

theorem color_size (x : Row n) (v : Bool) :
    occ x (v,false) + occ x (v,true) = weight (fun i => (bits x i == v)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← push_eq x,occ_push,occ_push,bits_push]
    have he : (fun i => (snocWord (bits (front x)) (endAt x).1 i == v)) =
        snocWord (fun i => bits (front x) i == v) ((endAt x).1 == v) := by
      funext i; rw [snocWord,snocWord]; split <;> rfl
    rw [he,weight_snoc,← ih]
    generalize endAt x = c
    rcases c with ⟨a,b⟩
    cases a <;> cases b <;> cases v <;> simp <;> omega

theorem complement (x : Word n) : weight (fun i => !x i) + weight x = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weight_last,weight_last x]
    have he : initWord (fun i => !x i) = (fun i => !(initWord x i)) := rfl
    rw [he]
    have h := ih (initWord x)
    cases x (Fin.last n) <;> simp <;> omega

theorem color_ones (x : Row n) :
    occ x (true,false) + occ x (true,true) = weight (bits x) := by
  simpa using color_size x true

theorem color_zeros (x : Row n) :
    occ x (false,false) + occ x (false,true) = n-weight (bits x) := by
  have h := color_size x false
  simp at h
  have := complement (bits x)
  omega

/-- The two binomial factors restore the original split-normalization. -/
theorem cancel (x : Row n) :
    mult x * choose (n-weight (bits x)) (occ x (false,true)) *
      choose (weight (bits x)) (occ x (true,true)) =
    fact (weight (bits x)) * fact (n-weight (bits x)) := by
  have e : ∀ i j s, i+j=s → choose s j * fact j * fact i = fact s := by
    intro i j s he
    have h := choose_mul_fact (n:=s) (k:=j) (by omega)
    rwa [show s-j=i by omega] at h
  have ha := e _ _ _ (color_zeros x)
  have hb := e _ _ _ (color_ones x)
  unfold mult
  rw [← ha,← hb]; grind

end Sampling
end Profiles
end VariableTree
