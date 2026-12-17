module

public import Sorting.Move

@[expose] public section

/-!
# A finite covering argument for the choice of operation

Either the raw supply is low, a comparison strategy can decrease the
potential and remaining work, or many keys have both target stocks.
-/

namespace Sorting.Stock
noncomputable section
open Finset Tourney
open scoped Classical

variable {I Ω Q : Type} [Fintype I] {c : Spec} {τ : I → Tag} {y : I → Span}
  {F : Ω → Q → Bool} {P : Ω → Prop} {X : I → Ω → ℝ}

def occupied (c : Spec) (τ : I → Tag) (k : Key → Tag) :=
  c.h.keys.filter fun x => loaded c τ (k x)

def Full (c : Spec) (τ : I → Tag) : Prop :=
  ∃ u, c.h.Active u ∧ c.h.keys.card ≤ 5*u.card ∧ ∀ x ∈ u, ∀ a, loaded c τ (.goal a x)

theorem both_full (ha : ∀ a, 6*c.h.keys.card ≤ 10*(occupied c τ (.goal a)).card) :
    Full c τ := by
  let u := occupied c τ (.goal true)
  let v := occupied c τ (.goal false)
  have hu : u ⊆ c.h.keys := filter_subset _ _
  have hv : v ⊆ c.h.keys := filter_subset _ _
  have ht := card_le_card (union_subset hu hv)
  have he := card_union_add_card_inter u v
  have h₁ : 6*c.h.keys.card ≤ 10*u.card := ha true
  have h₂ : 6*c.h.keys.card ≤ 10*v.card := ha false
  refine ⟨u ∩ v,⟨(inter_subset_left).trans hu,by omega⟩,by omega,?_⟩
  intro x hx a
  cases a
  · exact (mem_filter.mp (mem_inter.mp hx).2).2
  · exact (mem_filter.mp (mem_inter.mp hx).1).2

theorem collect {q : Prop} (hq : ¬q) (k l : Key → Tag)
    (ha : ∀ u, c.h.Active u → (∀ x ∈ u, loaded c τ (k x) ∧ ¬loaded c τ (l x)) → q) :
    10*(occupied c τ k).card ≤ c.h.keys.card + 10*(occupied c τ l).card := by
  let u := c.h.keys.filter fun x => loaded c τ (k x) ∧ ¬loaded c τ (l x)
  have hn : ¬c.h.keys.card ≤ 10*u.card := fun he =>
    hq (ha u ⟨filter_subset _ _,he⟩ fun _ hi => (mem_filter.mp hi).2)
  have hs : occupied c τ k ⊆ u ∪ occupied c τ l := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    by_cases he : loaded c τ (l x)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,he⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hy,he⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  omega

namespace Starter
variable [DecidableEq I] (h : Starter c τ y F P X)
include h

theorem started (hn : size c.top ≤ (bin τ .raw).card) (hq : ¬Progress c τ y F P X)
    (a : Bool) : 9*c.h.keys.card ≤ 10*(occupied c τ (.entry a)).card := by
  let u := c.h.keys.filter fun x => ¬loaded c τ (.entry a x)
  have he : ¬c.h.keys.card ≤ 10*u.card := fun he =>
    hq (h.enter (a := a) hn ⟨filter_subset _ _,he⟩ fun _ hi => (mem_filter.mp hi).2)
  have hs : c.h.keys ⊆ u ∪ occupied c τ (.entry a) := by
    intro x hx
    by_cases hm : loaded c τ (.entry a x)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,hm⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hm⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  omega

theorem direct (hd : c.h.direct = true) (hn : size c.top ≤ (bin τ .raw).card) :
    Progress c τ y F P X ∨ Full c τ := by
  apply or_iff_not_imp_left.mpr
  intro hq
  apply both_full
  intro a
  have h₁ := h.started hn hq a
  have h₂ := collect (c := c) (τ := τ) hq (.entry a) (.goal a)
    (fun _ hu hw => h.finish_whole (a := a) hu (by simpa only [destination,hd,ite_true] using hw))
  omega

end Starter

namespace Engine
variable [DecidableEq I] (h : Engine c τ y F P X)
include h

theorem supply (hn : size c.top ≤ (bin τ .raw).card) (hq : ¬Progress c τ y F P X) :
    ∃ v ⊆ Lines.usable c.H, c.H ≤ 100*v.card ∧ ∀ i ∈ v, loaded c τ (.pivot i) := by
  let v := (Lines.usable c.H).filter fun i => loaded c τ (.pivot i)
  let w := (Lines.usable c.H).filter fun i => ¬loaded c τ (.pivot i)
  have he : ¬c.H ≤ 100*w.card := fun he =>
    hq (h.pivots hn (filter_subset _ _) he fun _ hi => (mem_filter.mp hi).2)
  have hs : Lines.usable c.H ⊆ v ∪ w := by
    intro i hi
    by_cases hm : loaded c τ (.pivot i)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hm⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  have := h.rules.scales.usable_size
  exact ⟨v,filter_subset _ _,by omega,fun _ hi => (mem_filter.mp hi).2⟩

theorem replenish (hn : size c.top ≤ (bin τ .raw).card) :
    Progress c τ y F P X ∨ Full c τ := by
  apply or_iff_not_imp_left.mpr
  intro hq
  obtain ⟨v,hv,hm,hv'⟩ := h.supply hn hq
  apply both_full
  intro a
  have h₁ := h.starter.started hn hq a
  have h₂ := collect (c := c) (τ := τ) hq (.entry a) (.whole a)
    (fun _ hu hw => h.starter.finish_whole (a := a) hu (by
      simpa only [destination,h.rules.staged,Bool.false_eq_true,ite_false] using hw))
  have h₃ := collect (c := c) (τ := τ) hq (.whole a) (.half a)
    (fun _ => h.move (a := a) (dir := true) hv hm hv')
  have h₄ := collect (c := c) (τ := τ) hq (.half a) (.goal a)
    (fun _ => h.move (a := a) (dir := false) hv hm hv')
  omega

end Engine
end
end Sorting.Stock
