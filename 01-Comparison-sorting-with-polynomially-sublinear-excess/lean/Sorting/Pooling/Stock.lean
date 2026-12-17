module

public import Sorting.Pooling.Index

@[expose] public section

/-!
# Availability of pivot speeds after trimming and subsequent use
-/

namespace Sorting.Pooling.Gear
open Finset

noncomputable section


open scoped Classical

variable {I : Type} {H : ℕ} {M g : ℝ}

def Stock (H : ℕ) (g : ℝ) (v : Finset I) (z : I → Span) : Prop :=
  ∃ ks : Finset ℕ, ks ⊆ Lines.speeds H ∧ H ≤ 100*ks.card ∧
    ∀ k ∈ ks, ∃ i ∈ v, (z i).lo = 0 ∧ High.Pivot H k g (z i).hi

def Reserve (H : ℕ) (g M : ℝ) (v : Finset I) (z : I → Span) : Prop :=
  ∀ u ⊆ v, (v.card:ℝ)-u.card ≤ M → Stock H g u z

theorem Reserve.keep {v y : Finset I} {z t : I → Span} {c : ℝ}
    (h : Reserve H g M v z) (hy : y ⊆ v) (hz : ∀ i ∈ y, t i = z i)
    (hc : (v.card:ℝ)-y.card + c ≤ M) : Reserve H g c y t := by
  intro u hu he
  obtain ⟨ks,hs,hm,hk⟩ := h u (hu.trans hy) (by linarith only [he,hc])
  refine ⟨ks,hs,hm,?_⟩
  intro k hh
  obtain ⟨i,hi,ht⟩ := hk k hh
  exact ⟨i,hi,by rwa [hz i (hu hi)]⟩

theorem present (h : 100000 ≤ H) {f : I → Index H} {v : Finset I} (hm : 0 < M)
    (hl : loss (M • Fold.distribute (bank h) id - tally f v) ≤ M*9/10000) :
    H ≤ 100*(v.image f).card := by
  let y := univ \ v.image f
  let q := M • Fold.distribute (bank h) id
  have ht (i : Index H) (hi : i ∈ y) :
      M*(9/100) ≤ (H:ℝ)*max 0 ((q-tally f v) i) := by
    have h₀ : part f v i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have he := in_part.mp hj
      exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨j,he⟩)
    rw [Pi.sub_apply,tally,h₀,card_empty,Nat.cast_zero,sub_zero]
    have hh := mul_le_mul_of_nonneg_left (low h i) hm.le
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right 0 (q i)) (hp h).le)
    rw [mul_left_comm] at hh
    exact hh
  have hh := size_le_sum ht
  rw [←mul_sum] at hh
  have he := hh.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (subset_univ y) (fun _ _ _ => le_max_left _ _)).trans hl)
    (hp h).le)
  have hd : (y.card:ℝ)+(v.image f).card = Fintype.card (Index H) := by
    rw [←Nat.cast_add,card_sdiff_add_card_eq_card (subset_univ (v.image f)),card_univ]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply (mul_le_mul_iff_of_pos_right hm).mp
  linarith only [he,mul_le_mul_of_nonneg_right (many h) hm.le,
    congrArg (fun x : ℝ => x*M) hd,mul_pos (hp h) hm]

theorem reserve (h : 100000 ≤ H) {x : Lot I (Index H)} {δ c : ℝ}
    (hm : 0 < M) (ht : δ ≤ 1/100000) (hl : 6*δ ≤ 1/g^10)
    (hx : x.has (Tagged pitch δ)) (hc : x.counts ≤ M • Fold.distribute (bank h) id)
    (hd : loss (M • Fold.distribute (bank h) id-x.counts)+c ≤ M*9/10000) :
    Reserve H g c x.u x.z := by
  intro v hv he
  have hu := (tally_le x.f hv).trans hc
  have hh : loss (M • Fold.distribute (bank h) id - tally x.f v) ≤ M*9/10000 := by
    rw [loss_of_le hc] at hd
    rw [loss_of_le hu]
    simp only [Lot.counts,sum_sub_distrib,tally_sum] at hd ⊢
    linarith only [hd,he]
  refine ⟨(v.image x.f).image key,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact speeds h i
  · rw [card_image_of_injective _ (key_inj H)]
    exact present h hm hh
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact ⟨k,hk,(hx _ (hv hk)).1,pivot h ht hl (hx _ (hv hk)).2⟩

end
end Sorting.Pooling.Gear
