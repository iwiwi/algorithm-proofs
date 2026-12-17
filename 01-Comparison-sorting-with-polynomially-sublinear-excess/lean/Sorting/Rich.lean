module

public import Sorting.Phases

@[expose] public section

/-!
# Extracting many blocks that work at the same speed
-/

namespace Sorting
noncomputable section
open Finset
open scoped Classical

variable {α β : Type}

/-- If few blocks have size at least `a`, their combined size is small. -/
theorem rich_bound {u : Finset α} {w : α → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hh : ∀ i ∈ u, w i ≤ b) :
    ∑ i ∈ u, w i ≤ u.card*a + ((u.filter fun i => a ≤ w i).card:ℝ)*b := by
  rw [← sum_filter_add_sum_filter_not u (fun i => a ≤ w i),add_comm]
  apply add_le_add _ (sum_le_size (fun i hi => hh i (mem_filter.mp hi).1))
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le u (fun i => ¬a ≤ w i))) ha)
  exact sum_le_size fun _ hi => le_of_not_ge (mem_filter.mp hi).2

/-- Select a single column that keeps at least half of a family of rows. -/
theorem common_column {u : Finset α} {v : Finset β} (P : α → β → Prop)
    (hv : v.Nonempty)
    (h : ∀ i ∈ u, 2 * (v.filter fun j => ¬P i j).card ≤ v.card) :
    ∃ j ∈ v, u.card ≤ 2 * (u.filter fun i => P i j).card := by
  have hh (i : α) (hi : i ∈ u) : v.card ≤ ∑ j ∈ v, if P i j then (2:ℕ) else 0 := by
    have he := card_filter_add_card_filter_not (s := v) (P i)
    rw [← sum_filter,sum_const,smul_eq_mul]
    specialize h i hi
    linarith only [he,h]
  have he := sum_le_sum hh
  rw [sum_comm (s := u) (t := v),sum_const,smul_eq_mul,Nat.mul_comm] at he
  have ha : ∑ _j ∈ v, u.card ≤ ∑ j ∈ v, ∑ i ∈ u, if P i j then (2:ℕ) else 0 := by
    simpa only [sum_const,smul_eq_mul] using he
  obtain ⟨j,hj,h₁⟩ := exists_le_of_sum_le hv ha
  rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_comm] at h₁
  exact ⟨j,hj,h₁⟩

namespace Lines

structure Scale (H J : ℕ) (g : ℝ) : Prop where
  big : 100000 ≤ g
  h : (H:ℝ) = g^12
  j : (J:ℝ) = g^11

variable {H J i : ℕ} {g : ℝ} {s : Finset α} {f : α → ℝ}

theorem Scale.pos (h : Scale H J g) : 0 < g := by linarith only [h.big]
theorem Scale.one (h : Scale H J g) : 1 ≤ g := by linarith only [h.big]
theorem Scale.hp (h : Scale H J g) : 0 < H :=
  Nat.cast_pos.mp (h.h.symm ▸ pow_pos h.pos 12 : 0 < (H:ℝ))
theorem Scale.jp (h : Scale H J g) : 0 < J :=
  Nat.cast_pos.mp (h.j.symm ▸ pow_pos h.pos 11 : 0 < (J:ℝ))
theorem Scale.large (h : Scale H J g) {n : ℕ} (hn : 0 < n) : 100000 ≤ g^n :=
  h.big.trans (le_self_pow₀ h.one hn.ne')

theorem Scale.cloud (h : Scale H J g) (hm : g^3 ≤ (s.card:ℝ))
    (hs : Spaced s f (g^2)) (hspan : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ g^6) :
    Cloud H J (8/g^2) s f := by
  have hp := h.pos
  refine ⟨h.jp,Nat.cast_le.mp (h.j.le.trans ((pow_le_pow_right₀ h.one
    (show 11 ≤ 12 by decide)).trans h.h.ge)),⟨by positivity,?_⟩,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity),one_mul]
    linarith only [h.large (show 0 < 2 by decide)]
  · rw [h.h,h.j,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hm (pow_pos hp 11).le,pow_pos hp 14]
  · intro x hx y hy he
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hs x hx y hy he,sq_nonneg g]
  · intro x hx y hy
    rw [h.j,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (hspan x hx y hy) (sq_nonneg g),
      pow_le_pow_right₀ h.one (show 8 ≤ 11 by decide),
      pow_le_pow_right₀ h.one (show 2 ≤ 11 by decide),pow_pos hp 11]

theorem Scale.majority (h : Scale H J g) (hc : Cloud H J (8/g^2) s f)
    {v : Finset ℕ} (hs : v ⊆ speeds H) (hv : H ≤ 100*v.card) :
    2 * (v.filter fun i => ¬Works H J s f i).card ≤ v.card := by
  let A := v.filter fun i => ¬Works H J s f i
  have ha : (A.card:ℝ) ≤ ((bad H J s f).card:ℝ) := Nat.cast_le.mpr (card_le_card
    (filter_subset_filter _ hs))
  have hp := h.pos
  have hh := (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) J)).trans (bad_count hc)
  rw [h.j,h.h,mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh
  have hm : (H:ℝ) ≤ 100*v.card := by exact_mod_cast hv
  rw [h.h] at hm
  have he : 2*(A.card:ℝ) ≤ v.card := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos hp 13)).mp
    linarith only [hh,mul_le_mul_of_nonneg_right h.big (pow_pos hp 24).le,
      mul_le_mul_of_nonneg_right hm (pow_pos hp 13).le,pow_pos hp 24]
  exact_mod_cast he

end Lines
end
end Sorting
