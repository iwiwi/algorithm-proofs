module

public import Sorting.Collect

@[expose] public section

/-!
# Bounding the total cost carried by all partially processed items
-/

namespace Sorting.Stock
noncomputable section
open Finset

variable {I : Type} [Fintype I] {c : Spec} {τ : I → Tag} {y : I → Span} {r : Tag}
  {s : Span}

def row (c : Spec) (f : Bool → Key → Tag) :=
  (univ ×ˢ c.h.keys).image (fun t => f t.1 t.2)

theorem row_bound (c : Spec) (f : Bool → Key → Tag) :
    (row c f).card ≤ 2*c.h.keys.card := by
  unfold row
  apply card_image_le.trans
  simp

theorem row_mem {x : Key} {a : Bool} (f : Bool → Key → Tag) (hx : x ∈ c.h.keys) :
    f a x ∈ row c f := mem_image.mpr ⟨(a,x),mem_product.mpr ⟨mem_univ _,hx⟩,rfl⟩

def catalog (c : Spec) :=
  insert Tag.spent (((((Lines.speeds c.H).image Tag.pivot ∪ row c Tag.entry)
    ∪ row c Tag.whole) ∪ row c Tag.half) ∪ row c Tag.goal)

theorem catalog_bound (h : c.H ≤ c.h.keys.card) :
    (catalog c).card ≤ 10*c.h.keys.card := by
  have hh : 0 < c.h.keys.card := by rw [c.h.key_count];exact pow_pos c.h.qp _
  have hi : ((Lines.speeds c.H).image Tag.pivot).card ≤ c.H := by
    apply card_image_le.trans
    rw [Lines.speeds,Nat.card_Ico];omega
  have add (s : Finset Tag) (f : Bool → Key → Tag) :
      (s ∪ row c f).card ≤ s.card + 2*c.h.keys.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left (row_bound _ _) _)
  unfold catalog
  apply (card_insert_le _ _).trans
  apply (Nat.add_le_add_right (add _ _) _).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right (add _ _) _) _).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (add _ _) _) _) _).trans
  have := add ((Lines.speeds c.H).image Tag.pivot) Tag.entry
  omega

theorem in_catalog (he : c.correct r s) (hr : r ≠ .raw) : r ∈ catalog c := by
  cases r with
  | raw => contradiction
  | spent => exact mem_insert_self _ _
  | pivot j =>
    exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_image_of_mem _ (Lines.usable_sub _ he.1))))))
  | entry a x =>
    exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_right _ (row_mem _ he.1)))))
  | whole a x =>
    exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_union_right _ (row_mem _ he.1))))
  | half a x =>
    exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (row_mem _ he.1)))
  | goal a x => exact mem_insert_of_mem (mem_union_right _ (row_mem _ he.1))

theorem Stable.nonraw (h : Stable c τ y) (r : Tag) :
    ∑ _ ∈ (univ.filter (fun i => τ i ≠ .raw)).filter (fun i => τ i = r), cost r ≤
      (2*(c.cap:ℝ))*fourth := by
  by_cases he : r = .spent
  · subst r;simp only [cost,sum_const_zero];exact mul_nonneg (by positivity) fourth_p.le
  by_cases hf : r = .raw
  · subst r
    have ht : (univ.filter (fun i => τ i ≠ .raw)).filter (fun i => τ i = .raw) = ∅ := by
      ext i;simp
    rw [ht,sum_empty];exact mul_nonneg (by positivity) fourth_p.le
  apply (sum_le_size (fun _ _ => cmax r)).trans
  apply mul_le_mul_of_nonneg_right _ fourth_p.le
  exact_mod_cast (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
    (h.bound r hf he)

theorem Stable.liabilities (h : Stable c τ y) (hh : c.H ≤ c.h.keys.card) :
    (∑ i, cost (τ i)) ≤ (bin τ .raw).card*base +
      (c.h.keys.card:ℝ)*c.cap/25 := by
  have hs : ∀ i ∈ univ.filter (fun i => τ i ≠ .raw), τ i ∈ catalog c :=
    fun i hi => in_catalog (h.spec i) (mem_filter.mp hi).2
  rw [← sum_filter_add_sum_filter_not univ (fun i => τ i = .raw)]
  change (∑ i ∈ bin τ .raw, cost (τ i)) + (∑ i ∈ univ.filter (fun i => τ i ≠ .raw),
    cost (τ i)) ≤ _
  rw [sum_congr (s₁ := bin τ .raw) rfl (g := fun _ => base)
    (fun _ hi => by rw [mem_bin.mp hi];rfl),sum_const,nsmul_eq_mul,
    ← sum_fiberwise_of_maps_to' hs cost]
  apply add_le_add le_rfl
  apply (sum_le_size (fun r _ => h.nonraw r)).trans
  have hv : ((catalog c).card:ℝ) ≤ 10*c.h.keys.card := by exact_mod_cast catalog_bound hh
  apply (mul_le_mul_of_nonneg_right hv (mul_nonneg (by positivity) fourth_p.le)).trans
  exact le_of_eq (by rw [fourth];ring)

end
end Sorting.Stock
