module

public import Sorting.Pooling.Flow

@[expose] public section

/-!
# Exact counts, subpopulations and rounding down quotas
-/

namespace Sorting.Pooling
open Finset

noncomputable section

open scoped Classical

variable {A I : Type} {f g : I → A} {u v : Finset I} {x : A → ℝ}

def part (f : I → A) (u : Finset I) (a : A) := u.filter fun i => f i = a
def tally (f : I → A) (u : Finset I) (a : A) := ((part f u a).card:ℝ)

@[simp] theorem in_part {a : A} {i : I} : i ∈ part f u a ↔ i ∈ u ∧ f i = a :=
  mem_filter

theorem tally_eq (h : ∀ i ∈ u, f i = g i) : tally f u = tally g u := by
  funext a
  unfold tally part
  congr 2
  exact filter_congr (fun i hi => by rw [h i hi])

theorem tally_le (f : I → A) (h : u ⊆ v) : tally f u ≤ tally f v := fun _ =>
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))

@[simp] theorem tally_empty (f : I → A) : tally f ∅ = 0 := by
  ext i;simp [tally,part]

theorem tally_union [DecidableEq I] (f : I → A) (h : Disjoint u v) :
    tally f (u ∪ v) = tally f u + tally f v := by
  ext i
  rw [Pi.add_apply,tally,tally,tally,part,filter_union,card_union_of_disjoint
    (disjoint_of_subset_left (filter_subset _ _) (disjoint_of_subset_right
      (filter_subset _ _) h)),Nat.cast_add]
  rfl

theorem tally_sub [DecidableEq I] (f : I → A) (h : u ⊆ v) : tally f (v \ u) = tally f v-tally f u := by
  rw [eq_sub_iff_add_eq,← tally_union _ sdiff_disjoint,sdiff_union_of_subset h]

theorem tidy (x : A → ℝ) (f : I → A) (u : Finset I) :
    ∃ v ⊆ u, ∀ i, tally f v i = min (tally f u i) (⌊x i⌋₊:ℝ) := by
  have pick (i) : ∃ w ⊆ part f u i, w.card = min (part f u i).card ⌊x i⌋₊ :=
    exists_subset_card_eq (min_le_left _ _)
  choose w hw he using pick
  let v := u.filter (fun i => i ∈ w (f i))
  refine ⟨v,filter_subset _ _,fun a => ?_⟩
  have hh : part f v a = w a := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi,hf⟩ := in_part.mp hi
      exact hf ▸ (mem_filter.mp hi).2
    · intro hi
      obtain ⟨hu,hf⟩ := in_part.mp (hw a hi)
      exact in_part.mpr ⟨mem_filter.mpr ⟨hu,by rwa [hf]⟩,hf⟩
  rw [tally,hh,he,Nat.cast_min,tally]

variable [Fintype A]

theorem tally_sum (f : I → A) (u : Finset I) : ∑ i, tally f u i = u.card := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,tally,part] using
    (sum_fiberwise u f (fun _ => (1:ℝ)))

theorem tally_value (f : I → A) (u : Finset I) (w : A → ℝ) :
    value w (tally f u) = ∑ i ∈ u, w (f i) := by
  rw [← sum_fiberwise_of_maps_to' (fun i (_ : i ∈ u) => mem_univ (f i)) w]
  apply sum_congr rfl
  intro i _
  rw [sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem tally_cap (f : I → A) (u : Finset I) : Capped (tally f u) u.card :=
  ⟨fun _ => Nat.cast_nonneg _,(tally_sum f u).le⟩

theorem tally_trim (h : ∀ i, 0 ≤ x i) (f : I → A) (u : Finset I) :
    ∃ v ⊆ u, tally f v ≤ x ∧ loss (x-tally f v) ≤ loss (x-tally f u)+Fintype.card A := by
  obtain ⟨v,hv,he⟩ := tidy x f u
  refine ⟨v,hv,fun i => (he i).le.trans ((min_le_right _ _).trans (Nat.floor_le (h i))),?_⟩
  have hc : (Fintype.card A:ℝ) = ∑ _i : A, (1:ℝ) := by simp
  unfold loss
  rw [hc,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Pi.sub_apply,Pi.sub_apply,he]
  apply max_le
  · exact add_nonneg (le_max_left _ _) zero_le_one
  rcases le_total (tally f u i) (⌊x i⌋₊:ℝ) with hl | hl
  · rw [min_eq_left hl]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  · rw [min_eq_right hl]
    linarith only [Nat.lt_floor_add_one (x i),le_max_left (0:ℝ) (x i-tally f u i)]

end
end Sorting.Pooling
