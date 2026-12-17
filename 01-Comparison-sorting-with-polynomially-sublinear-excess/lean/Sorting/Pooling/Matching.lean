module

public import Sorting.Pooling.Settle
public import Sorting.Pooling.Stream

@[expose] public section

/-!
# The exact number of pairs paid for by a delivered population
-/

namespace Sorting.Pooling
open Finset

noncomputable section

namespace Pair
open scoped Classical

variable {I A : Type} [Fintype A] [DecidableEq I] {z : I → Span}
  {L B θ : ℝ} {f : I → Bool × A} {u v : Finset I}

def overlap (q : Bool × A → ℝ) := ∑ a, min (q (true,a)) (q (false,a))

theorem lower (x y : Bool × A → ℝ) : overlap x ≤ overlap y+loss (x-y) := by
  unfold overlap loss
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Pi.sub_apply]
  have h₁ := le_max_right 0 (x (true,i)-y (true,i))
  have h₂ := le_max_right 0 (x (false,i)-y (false,i))
  have h₃ := le_max_left 0 (x (true,i)-y (true,i))
  have h₄ := le_max_left 0 (x (false,i)-y (false,i))
  rcases le_total (y (true,i)) (y (false,i)) with he|he
  · rw [min_eq_left he]
    linarith only [h₁,h₄,min_le_left (x (true,i)) (x (false,i))]
  · rw [min_eq_right he]
    linarith only [h₂,h₃,min_le_right (x (true,i)) (x (false,i))]

omit [Fintype A] in
theorem erase_count {a : Bool × A} {i : I} (hi : i ∈ v) :
    tally f v a = tally f (v.erase i) a + if f i = a then 1 else 0 := by
  have hd : Disjoint (v.erase i) {i} := by simp
  have he := congrFun (tally_union f hd) a
  rw [union_comm,singleton_union,insert_erase hi,Pi.add_apply] at he
  rw [he]
  simp [tally,part,filter_singleton]
  split <;> simp

theorem overlap_erase {a : A} {i j : I} (hi : i ∈ v) (hj : j ∈ v.erase i)
    (he : f i = (true,a)) (he' : f j = (false,a)) :
    overlap (tally f v) = overlap (tally f ((v.erase i).erase j))+1 := by
  unfold overlap
  rw [show (1:ℝ) = ∑ t : A, if t=a then (1:ℝ) else 0 by simp,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [erase_count hi,erase_count hi,erase_count hj,erase_count hj,he,he']
  by_cases ht : t = a
  · subst t
    simp [min_add_add_right]
  · simp [ht,Ne.symm ht]

theorem match_exists (hv : v ⊆ u)
    (h : ∀ a, ∀ i ∈ v, ∀ j ∈ v, f i = (true,a) → f j = (false,a) →
      Good (z i) (z j) L B θ) :
    ∃ m, Pairs z L B θ u m ∧ (m:ℝ) = overlap (tally f v) := by
  induction hk : v.card using Nat.strong_induction_on generalizing v u with
  | ind k ih =>
    by_cases hh : ∃ a, ∃ i ∈ v, ∃ j ∈ v, f i = (true,a) ∧ f j = (false,a)
    · obtain ⟨a,i,hi,j,hj,he,he'⟩ := hh
      have hn : j ≠ i := by intro e;subst j;simp [he] at he'
      have hje := mem_erase.mpr ⟨hn,hj⟩
      have hv' : (v.erase i).erase j ⊆ (u.erase i).erase j :=
        erase_subset_erase _ (erase_subset_erase _ hv)
      have hsub : (v.erase i).erase j ⊆ v := (erase_subset _ _).trans (erase_subset _ _)
      have hl : ((v.erase i).erase j).card < k :=
        (card_erase_le.trans_lt (card_erase_lt_of_mem hi)).trans_eq hk
      obtain ⟨m,hp,hm⟩ := ih _ hl hv' (fun a i hi j hj => h a i (hsub hi) j (hsub hj)) rfl
      refine ⟨m+1,.more (hv hi) (mem_erase.mpr ⟨hn,hv hj⟩) (h a i hi j hj he he') hp,?_⟩
      rw [Nat.cast_succ,hm,overlap_erase hi hje he he']
    refine ⟨0,.nil _,?_⟩
    rw [Nat.cast_zero,overlap]
    symm
    apply sum_eq_zero
    intro a _
    have hcase : part f v (true,a) = ∅ ∨ part f v (false,a) = ∅ := by
      by_contra! hc
      obtain ⟨i,hi⟩ := hc.1
      obtain ⟨j,hj⟩ := hc.2
      exact hh ⟨a,i,(in_part.mp hi).1,j,(in_part.mp hj).1,(in_part.mp hi).2,(in_part.mp hj).2⟩
    unfold tally
    rcases hcase with he | he <;> simp [he]
end Pair

end
end Sorting.Pooling
