module

public import Sorting.Multiplicity

@[expose] public section

/-!
# Cells met by the two endpoints

The pairs lie in a thin strip. A thinner strip compensates for larger
multiplicity in the fine cells.
First count the possible cells in one coordinate. With that cell fixed
the range of the difference bounds the count for the other coordinate.
-/

namespace Sorting
noncomputable section
open Finset
open scoped Classical

variable {α : Type} {u : Finset α} {f w : α → ℝ} {p m : ℕ} {a d : ℝ}

theorem cell_strip {z K : ℝ} (hz : 0 ≤ z) (hk : 0 ≤ K)
    (hwgt : K*(16/1000)*(z+3/1000000) ≤ 1/20)
    (hp : 1000000 ≤ (p:ℝ)) (hm : 1000000 ≤ (m:ℝ))
    (hf : ∀ i ∈ u, 0 ≤ f i ∧ a ≤ f i ∧ f i ≤ a+15/1000)
    (hw : ∀ i ∈ u, 0 ≤ w i ∧ d ≤ w i - f i ∧ w i - f i ≤ d+z) :
    K*((u.image (addr f w p m)).card:ℝ) ≤ (p:ℝ)*m/20 := by
  let t := u.image (addr f w p m)
  let s := projection u f p
  have hp' : 0 < (p:ℝ) := by linarith only [hp]
  have hh : (s.card:ℝ) ≤ (16/1000)*p := by
    have hh' := projection_bound (by linarith : a ≤ a+15/1000) p hf
    linarith only [hh',hp]
  have hv (k) (_ : k ∈ s) : ((t.filter fun i => i.1 = k).card:ℝ) ≤ (z+3/1000000)*m := by
    let v := u.filter fun i => tile p (f i) = k
    let blockKeys := t.filter fun i => i.1 = k
    have hi : Set.InjOn Prod.snd (blockKeys : Set Key) :=
      fun _ h₁ _ h₂ he => Prod.ext (((mem_filter.mp h₁).2).trans (mem_filter.mp h₂).2.symm) he
    have hs : blockKeys.image Prod.snd ⊆ projection v w m := by
      intro i hi'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
      obtain ⟨hj',he⟩ := mem_filter.mp hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj'
      exact mem_image_of_mem (fun y => tile m (w y)) (mem_filter.mpr ⟨hx,he⟩)
    have hl : 1/(p:ℝ) ≤ 1/1000000 := one_div_le_one_div_of_le (by norm_num) hp
    have hr : ((projection v w m).card:ℝ) ≤ m*(((k:ℝ)/p+d+z+1/1000000)-((k:ℝ)/p+d))+2 := by
      apply projection_bound (by linarith) m
      intro i hi'
      obtain ⟨hu,he⟩ := mem_filter.mp hi'
      have h₁ : (k:ℝ)/p ≤ f i := by
        rw [div_le_iff₀ hp',mul_comm,← he]
        exact tile_le (hf i hu).1 p
      have h₂ : f i < (k:ℝ)/p+1/p := by
        rw [← add_div,lt_div_iff₀ hp',mul_comm,← he]
        exact tile_gt _ _
      obtain ⟨hn,h₃,h₄⟩ := hw i hu
      exact ⟨hn,by linarith only [h₁,h₃],by linarith only [h₂,h₄,hl]⟩
    have hc : (blockKeys.card:ℝ) ≤ (projection v w m).card := by
      rw [← card_image_of_injOn hi];exact Nat.cast_le.mpr (card_le_card hs)
    change (blockKeys.card:ℝ) ≤ _
    linarith only [hr,hc,hm]
  have hn : ∀ i ∈ t, i.1 ∈ s := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem (fun y => tile p (f y)) hx
  have ht := count_fibers (f := Prod.fst) hn hv
  apply (mul_le_mul_of_nonneg_left ht hk).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ (z+3/1000000)*m)) hk).trans
  linarith only [mul_le_mul_of_nonneg_right hwgt (by positivity : 0 ≤ (p:ℝ)*m)]

theorem Layout.strip {h : Layout} {u : Finset Key} (ha : h.Active u) (a dir : Bool)
    (m : ℕ) (hm : h.P ≤ m) :
    Layout.boundK a * ((u.image (addr (h.W a dir) (h.W a (!dir)) h.groups m)).card:ℝ) ≤
      (h.groups:ℝ)*m/20 := by
  let z : ℝ := if a then 1/20000 else 3/1000
  let v : ℝ := if a then 7*h.T/4 else 6*h.T
  have hv (i) (hi : i ∈ u) : v ≤ h.len a i ∧ h.len a i ≤ v+z := by
    have ht := h.curve (ha.1 hi)
    unfold v z
    cases a <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;>
      constructor <;> linarith only [ht.dmin,ht.dmax,ht.wmin,ht.wmax,h.high]
  refine cell_strip (a := if dir then 1/5 else 195/1000)
    (d := if dir then -(v+z) else v) (z := z)
    (by unfold z;split <;> norm_num) (by cases a <;> norm_num [boundK])
    (by unfold z;cases a <;> norm_num [boundK]) h.groups_bound (h.pbig.trans (Nat.cast_le.mpr hm)) ?_ ?_
  · intro i hi
    obtain ⟨h₁,h₂⟩ := h.mid_range (ha.1 hi)
    obtain ⟨h₃,h₄⟩ := h.lengths a (ha.1 hi)
    cases dir <;> simp only [W,ite_true,Bool.false_eq_true,ite_false] <;>
      refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]
  · intro i hi
    obtain ⟨h₁,h₂⟩ := h.mid_range (ha.1 hi)
    obtain ⟨h₃,h₄⟩ := h.lengths a (ha.1 hi)
    obtain ⟨hl,hu⟩ := hv i hi
    cases dir <;> simp only [W,ite_true,Bool.false_eq_true,ite_false,Bool.not_false,Bool.not_true] <;>
      refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,hl,hu]

end
end Sorting
