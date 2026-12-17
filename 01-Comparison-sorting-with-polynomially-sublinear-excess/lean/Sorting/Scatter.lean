module

public import Sorting.Chart
public import Sorting.Dense

@[expose] public section

/-!
# Separated choices for tournament and pivot searches
-/

namespace Sorting
noncomputable section
open Finset
open scoped Classical

variable {α : Type} {s u : Finset α} {f w y : α → ℝ} {L p m R : ℕ} {g d r : ℝ}

theorem projection_pack (s : Finset α) (hd : 0 < d) (hr : 0 < r) (hl : r ≤ L*d)
    (hf : ∀ i ∈ s, 0 ≤ f i)
    (hy : ∀ i ∈ s, |y i - r*f i| ≤ d) :
    ∃ t ⊆ s, Spaced t y d ∧
      ((projection s f L).card:ℝ)*r ≤ 6*L*d*t.card := by
  obtain ⟨t,ht,hs,he⟩ := select_spaced s y hd
  let around j := s.filter fun i => |y i - y j| < d
  have ha (j) : ((projection (around j) f L).card:ℝ) ≤ 6*L*d/r := by
    have hh : (y j-2*d)/r ≤ (y j+2*d)/r :=
      div_le_div_of_nonneg_right (by linarith only [hd]) hr.le
    have hv (i) (hi : i ∈ around j) :
        0 ≤ f i ∧ (y j-2*d)/r ≤ f i ∧ f i ≤ (y j+2*d)/r := by
      obtain ⟨hu,hv⟩ := mem_filter.mp hi
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hv
      obtain ⟨h₃,h₄⟩ := abs_le.mp (hy i hu)
      rw [div_le_iff₀ hr,le_div_iff₀ hr]
      exact ⟨hf i hu,by linarith only [h₁,h₄],by linarith only [h₂,h₃]⟩
    apply (projection_bound hh L hv).trans
    rw [← sub_div,← mul_div_assoc,le_div_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne']
    linarith only [hl]
  have hv : ((projection s f L).card:ℝ) ≤ t.card*(6*L*d/r) := by
    apply card_cover (w := fun j => projection (around j) f L) _ (fun j _ => ha j)
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj,hl'⟩ := he x hx
    exact ⟨j,hj,mem_image_of_mem _ (show x ∈ around j from mem_filter.mpr ⟨hx,hl'⟩)⟩
  rw [← mul_div_assoc,le_div_iff₀ hr,mul_comm (t.card:ℝ)] at hv
  exact ⟨t,ht,hs,hv⟩

theorem Chart.scatter {K : ℝ} (h : Chart u f w L K) (hp : 0 < p) (hm : 0 < m) (hm' : m = L ∨ 10*m ≤ L)
    (hb : K*((u.image (addr f w p m)).card:ℝ) ≤ (p:ℝ)*m/20)
    (hg : 10^25 ≤ g) (hl : 1000*g^6 ≤ R) (hr : R ≤ L)
    (hy : ∀ x ∈ frequent u f w L p m, |y x-R*f x| ≤ 1)
    (hx : ∀ x ∈ frequent u f w L p m, (R:ℝ)/10 ≤ y x ∧ y x ≤ 3*R/10) :
    ∃ t ⊆ frequent u f w L p m, Lines.Dense R g t y := by
  let s := frequent u f w L p m
  have hs : s ⊆ u := filter_subset _ _
  have hg' : 1 ≤ g := by linarith only [hg]
  have hg₂ := one_le_pow₀ (n := 2) hg'
  have hv : 0 < (R:ℝ) := by linarith only [hl,one_le_pow₀ (n := 6) hg']
  have ht : (R:ℝ) ≤ L*g^2 := (Nat.cast_le.mpr hr).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hg₂)
  obtain ⟨t,hs',he,hh⟩ := projection_pack s (y := y) (zero_lt_one.trans_le hg₂) hv ht
    (fun x hi => (h.fst x (hs hi)).1) (fun x hi => (hy x hi).trans hg₂)
  have hp' := Nat.cast_pos (α := ℝ) |>.mpr h.pos
  have hw : (s.card:ℝ) ≤ 26000*(projection s f L).card*(L:ℝ) :=
    (h.bound s hs).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right h.high (Nat.cast_nonneg _))
      (Nat.cast_le.mpr (projection_le h.pos (fun i hi => h.snd i (hs hi))))
      (Nat.cast_nonneg _) (by positivity))
  have hc : (L:ℝ)^2 ≤ 20000*s.card := h.many_full hp hm hm' hb
  have h₁ : (L:ℝ) ≤ 10^9*(projection s f L).card := by
    apply (mul_le_mul_iff_of_pos_right hp').mp
    linarith only [hw,hc,Nat.cast_nonneg (α := ℝ) s.card]
  refine ⟨t,hs',hl,?_,he,fun x hi => hx x (hs' hi)⟩
  apply (mul_le_mul_iff_of_pos_left hp').mp
  have h₂ := mul_le_mul_of_nonneg_left hg (show 0 ≤ (L:ℝ)*g^2*t.card by positivity)
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hv.le,hh,
    show 0 ≤ (L:ℝ)*g^2*t.card by positivity]

end
end Sorting
