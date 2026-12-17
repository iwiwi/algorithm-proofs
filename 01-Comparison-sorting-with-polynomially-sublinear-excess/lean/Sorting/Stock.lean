module

public import Sorting.Labels

@[expose] public section

/-!
# Stock accounting and the local progress certificate
-/

namespace Sorting.Stock
noncomputable section
open Finset

variable {I Ω Q : Type} [Fintype I]

def bin (τ : I → Tag) (r : Tag) := univ.filter fun i => τ i = r
def weight (τ : I → Tag) := ∑ i, rank (τ i)
def loaded (c : Spec) (τ : I → Tag) (r : Tag) := c.cap ≤ (bin τ r).card

structure Stable (c : Spec) (τ : I → Tag) (y : I → Span) : Prop where
  unit : ∀ i, (y i).Within 1
  spec : ∀ i, c.correct (τ i) (y i)
  bound : ∀ r, r ≠ .raw → r ≠ .spent → (bin τ r).card ≤ 2*c.cap

def potential (c : Spec) (τ : I → Tag) (y : I → Span) :=
  ∑ i, ((y i).fee c.B c.θ - c.β (τ i))

def Located (X : I → Ω → ℝ) (ω : Ω) (z : I → Span) := ∀ i, (z i).Has (X i ω)

def Step (c : Spec) (τ : I → Tag) (y : I → Span) (X : I → Ω → ℝ)
    (ω : Ω) (z : I → Span) (d : ℕ) : Prop :=
  Located X ω z ∧ ∃ σ, Stable c σ z ∧ weight σ < weight τ ∧
    (d:ℝ)+potential c σ z ≤ potential c τ y

def Progress (c : Spec) (τ : I → Tag) (y : I → Span)
    (F : Ω → Q → Bool) (P : Ω → Prop) (X : I → Ω → ℝ) :=
  Game F P (Step c τ y X)

variable {c : Spec} {τ σ : I → Tag} {y z : I → Span} {r : Tag} {u v : Finset I}
  {F : Ω → Q → Bool} {P : Ω → Prop} {X : I → Ω → ℝ} {ω : Ω} {d : ℕ} {a : ℝ}

@[simp] theorem mem_bin {i : I} : i ∈ bin τ r ↔ τ i = r := by simp [bin]

theorem Stable.in_bin (h : Stable c τ y) {i : I} (hi : i ∈ bin τ r) :
    c.correct r (y i) := (mem_bin.mp hi) ▸ h.spec i

theorem value_bin (c : Spec) (h : u ⊆ bin τ r) :
    ∑ i ∈ u, c.β (τ i) = u.card*c.β r := by
  rw [sum_congr rfl (g := fun _ => c.β r) (fun i hi => congrArg c.β (mem_bin.mp (h hi))),
    sum_const,nsmul_eq_mul]

variable [DecidableEq I]

theorem stable_patch (h : Stable c τ y) (hu : ∀ i ∈ u, (z i).Within 1)
    (hv : ∀ i ∈ u, c.correct (σ i) (z i))
    (hr : ∀ i ∈ u, σ i ≠ .spent → ¬loaded c τ (σ i))
    (hw : v.card ≤ c.cap) (he : ∀ i ∈ u, σ i ≠ .spent → i ∈ v) :
    Stable c (patch u σ τ) (patch u z y) := by
  constructor
  · intro i
    unfold patch
    split
    · apply hu;assumption
    · exact h.unit i
  · intro i
    unfold patch
    split
    · apply hv;assumption
    · exact h.spec i
  · intro r ha hb
    by_cases hl : loaded c τ r
    · apply le_trans _ (h.bound r ha hb)
      apply card_le_card
      intro i hi
      rw [mem_bin,patch] at hi
      split at hi
      next hi' => exact (hr i hi' (by rw [hi];exact hb) (by rw [hi];exact hl)).elim
      next => exact mem_bin.mpr hi
    · have hs : bin (patch u σ τ) r ⊆ bin τ r ∪ v := by
        intro i hi
        rw [mem_bin,patch] at hi
        split at hi
        next hi' => exact mem_union_right _ (he i hi' (by rw [hi];exact hb))
        next => exact mem_union_left _ (mem_bin.mpr hi)
      have hh := (card_le_card hs).trans (card_union_le _ _)
      unfold loaded at hl
      omega

theorem weight_patch (hu : u.Nonempty) (hr : ∀ i ∈ u, rank (σ i) < rank (τ i)) :
    weight (patch u σ τ) < weight τ := by
  obtain ⟨i,hi⟩ := hu
  apply sum_lt_sum
  · intro j _
    by_cases hj : j ∈ u
    · rw [patch,ite_eq_left hj]; exact (hr j hj).le
    · rw [patch,ite_eq_right hj]
  · exact ⟨i,mem_univ _,by rw [patch,ite_eq_left hi];exact hr i hi⟩

theorem potential_patch (c : Spec) (τ σ : I → Tag) (y z : I → Span) (u : Finset I) :
    potential c (patch u σ τ) (patch u z y) - potential c τ y =
      delta u y z c.B c.θ - (∑ i ∈ u, c.β (σ i)) + ∑ i ∈ u, c.β (τ i) := by
  rw [potential,potential,← sum_sub_distrib,← sum_subset (subset_univ u)]
  · rw [delta,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [patch,patch,ite_eq_left hi,ite_eq_left hi];ring
  · intro i _ hi
    simp [patch,hi]

theorem install (h : Stable c τ y) (hx : Located X ω y) (hu : u.Nonempty)
    (hv : v ⊆ u) (hw : v.card ≤ c.cap)
    (hp : ∀ i ∈ u, 0 < rank (τ i))
    (hz : ∀ i ∈ u, (z i).Within 1 ∧ (z i).Has (X i ω))
    (hr : ∀ i ∈ v, ∃ t, c.correct t (z i) ∧ ¬loaded c τ t ∧
      rank t < rank (τ i) ∧ c.β t = a)
    (hc : (d:ℝ) + delta u y z c.B c.θ ≤ a*v.card - ∑ i ∈ u, c.β (τ i)) :
    Step c τ y X ω (patch u z y) d := by
  classical
  have he (i : I) : ∃ t : Tag, (i ∈ v → c.correct t (z i) ∧ ¬loaded c τ t ∧
      rank t < rank (τ i) ∧ c.β t = a) ∧ (i ∉ v → t = .spent) := by
    by_cases hi : i ∈ v
    · obtain ⟨t,ht⟩ := hr i hi
      exact ⟨t,fun _ => ht,fun hh => (hh hi).elim⟩
    · exact ⟨.spent,fun hh => (hi hh).elim,fun _ => rfl⟩
  choose σ hσ hσ' using he
  have hg (i) (hi : i ∈ u) : c.correct (σ i) (z i) ∧ rank (σ i) < rank (τ i) := by
    by_cases hm : i ∈ v
    · exact ⟨(hσ i hm).1,(hσ i hm).2.2.1⟩
    · rw [hσ' i hm];exact ⟨trivial,hp i hi⟩
  have hh (i) (_ : i ∈ u) (h : σ i ≠ .spent) : i ∈ v :=
    Classical.byContradiction fun h' => h (hσ' i h')
  have hval : ∑ i ∈ u, c.β (σ i) = a*v.card := by
    rw [← sum_subset hv (fun i _ hi => by rw [hσ' i hi,Spec.β,cost,mul_zero]),
      sum_congr rfl (g := fun _ => a) (fun i hi => (hσ i hi).2.2.2),
      sum_const,nsmul_eq_mul,mul_comm]
  have ht := stable_patch h (fun _ hi => (hz _ hi).1) (σ := σ) (fun _ hi => (hg _ hi).1)
    (fun _ hi hh' => (hσ _ (hh _ hi hh')).2.1) hw hh
  refine ⟨?_,_,ht,weight_patch hu (fun _ hi => (hg _ hi).2),?_⟩
  · intro i
    unfold patch
    split
    next hi => exact (hz i hi).2
    next => exact hx i
  · linarith only [hc,hval,potential_patch c τ σ y z u]

end
end Sorting.Stock
