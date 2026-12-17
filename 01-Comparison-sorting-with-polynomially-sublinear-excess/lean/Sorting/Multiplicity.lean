module

public import Sorting.EndpointPack

@[expose] public section

/-!
# Multiplicity of fine endpoint cells

The two endpoint coordinates determine the midpoint and length. A
pair of cells limits the first grid index to six possibilities. The
long lengths have a steeper slope, giving a smaller multiplicity bound
on that side of the target curve.
-/

namespace Sorting.Layout
noncomputable section
open Finset
open scoped Classical

def boundK (a : Bool) : ℝ := if a then 26000 else 900

variable {h : Layout} {x y : Key} {s u : Finset Key}

theorem long_index (hx : x ∈ h.keys) (hy : y ∈ h.keys) (he : y.2 ≤ x.2) :
    (x.2:ℝ)-y.2 ≤ 1400*h.Q*(h.len false x-h.len false y) := by
  have hq : 0 < (h.Q:ℝ) := Nat.cast_pos.mpr h.qp
  have h₁ : h.param y ≤ h.param x := by
    rw [param,param]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (by positivity))
  have h₂ : h.param x-h.param y ≤ 70*(h.len false x-h.len false y) := by
    have hh := mul_le_mul_of_nonneg_right h.low (sub_nonneg.mpr h₁)
    have hm := (Match.longRatio_growth h.bp h.small (h.param_range hy).1 (h.param_range hx).2 h₁).1
    simp only [len,Bool.false_eq_true,ite_false]
    linarith only [hh,mul_le_mul_of_nonneg_left hm h.tp.le]
  rw [param,param,add_sub_add_left_eq_sub,← sub_div,div_le_iff₀ (by positivity)] at h₂
  linarith only [h₂]

theorem joint_cells (h : Layout) (a : Bool) (hs : s ⊆ h.keys)
    (h₁ : ∀ x ∈ s, ∀ y ∈ s, h.mid x - h.mid y ≤ h.e)
    (h₂ : ∀ x ∈ s, ∀ y ∈ s, h.len a x - h.len a y ≤ 2*h.e) :
    (s.card:ℝ) ≤ boundK a := by
  have hq : 0 < (h.Q:ℝ) := Nat.cast_pos.mpr h.qp
  have hl : (h.L:ℝ) = 20*h.Q := by rw [L,Nat.cast_mul,Nat.cast_ofNat]
  have hi : ((s.image Prod.fst).card:ℝ) ≤ 6 := by
    have hv := range_count (t := s) (f := Prod.fst) (show (0:ℝ) < 1 by norm_num)
      (show (0:ℝ) ≤ 5 by norm_num) (by
        intro x hx y hy
        have ht := h₁ x hx y hy
        rw [mid,mid,add_sub_add_left_eq_sub,← sub_div,e,hl] at ht
        field_simp at ht
        linarith only [ht])
    linarith only [hv]
  have hj : ((s.image Prod.snd).card:ℝ) ≤ (if a then 4200 else 140) + 1 := by
    rw [← one_mul ((↑(s.image Prod.snd).card):ℝ)]
    apply range_count (by norm_num) (by split <;> norm_num)
    intro x hx y hy
    rcases le_total y.2 x.2 with he|he
    · have hu := h₂ x hx y hy
      rw [e,hl,← mul_div_assoc,le_div_iff₀ (by positivity)] at hu
      cases a
      · change _ ≤ 140
        linarith only [hu,long_index (hs hx) (hs hy) he]
      · change _ ≤ 4200
        linarith only [hu,index_inc true (hs hx) (hs hy) he]
    · have he' := sub_nonpos.mpr (Nat.cast_le (α := ℝ) |>.mpr he)
      split <;> linarith only [he']
  have hc : (s.card:ℝ) ≤ ((s.image Prod.fst).card:ℝ)*(s.image Prod.snd).card := by
    have hs' : s ⊆ (s.image Prod.fst ×ˢ s.image Prod.snd) := by
      intro x hx
      exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
    have hh := card_le_card hs'
    rw [card_product] at hh
    exact_mod_cast hh
  apply hc.trans
  apply (mul_le_mul hi hj (by positivity) (by norm_num)).trans
  cases a <;> norm_num [boundK]

theorem multiplicity (h : Layout) (a : Bool) (hs : s ⊆ h.keys) :
    (s.card:ℝ) ≤ boundK a * (projection s (h.W a true) h.L).card *
      (projection s (h.W a false) h.L).card := by
  let v := h.W a true
  let w := h.W a false
  let f := addr v w h.L h.L
  let t := (projection s v h.L ×ˢ projection s w h.L)
  have ht : ∀ i ∈ s, f i ∈ t := by
    intro i hi
    exact mem_product.mpr ⟨mem_image_of_mem (fun x => tile h.L (v x)) hi,
      mem_image_of_mem (fun x => tile h.L (w x)) hi⟩
  have hb (k) (_ : k ∈ t) : ((s.filter fun i => f i = k).card:ℝ) ≤ boundK a := by
    let c := s.filter fun i => f i = k
    have hsub : c ⊆ h.keys := (filter_subset _ _).trans hs
    have hp (dir) (x) (hx : x ∈ c) : 0 ≤ h.W a dir x :=
      le_trans (by norm_num) (h.ends a dir (hsub hx)).1
    have he (x) (hx : x ∈ c) (y) (hy : y ∈ c) :
        |h.W a true x - h.W a true y| ≤ h.e ∧
        |h.W a false x - h.W a false y| ≤ h.e := by
      have hi := ((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm
      exact ⟨tile_close h.lp (hp _ _ hx) (hp _ _ hy) (congrArg Prod.fst hi),
        tile_close h.lp (hp _ _ hx) (hp _ _ hy) (congrArg Prod.snd hi)⟩
    apply h.joint_cells a hsub <;> intro x hx y hy <;>
      obtain ⟨h₁,h₂⟩ := he x hx y hy <;>
      simp only [W,ite_true,Bool.false_eq_true,ite_false,abs_le] at h₁ h₂ <;>
      linarith only [h₁.2,h₂.1,h₂.2]
  have hh := count_fibers ht hb
  unfold t at hh
  rw [card_product,Nat.cast_mul] at hh
  apply hh.trans
  exact le_of_eq (by unfold v w;ring)

theorem end_chart (h : Layout) (ha : h.Active u) (a : Bool) :
    Chart u (h.W a true) (h.W a false) h.L (boundK a) := by
  refine ⟨h.lp,by cases a <;> norm_num [boundK],by cases a <;> norm_num [boundK],
    fun _ hs => h.multiplicity a (hs.trans ha.1),?_,?_,?_⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := h.ends a true (ha.1 hi)
    constructor <;> linarith only [h₁,h₂]
  · intro i hi
    obtain ⟨h₁,h₂⟩ := h.ends a false (ha.1 hi)
    constructor <;> linarith only [h₁,h₂]
  · rw [L,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [pop ha]

end
end Sorting.Layout
