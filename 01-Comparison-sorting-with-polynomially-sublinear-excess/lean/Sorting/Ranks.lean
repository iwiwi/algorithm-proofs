module

public import Sorting.Diffuse
public import Sorting.Retention

@[expose] public section

/-!
# Interior tournament ranks
-/

namespace Sorting.Tourney
noncomputable section
open Finset

def huge : ℝ := (size 55:ℝ)
def margin (r : ℕ) := size (105+19*r)
def edgeLoss (r : ℕ) : ℝ := 1/(huge*(size r:ℝ))
def Good (r i : ℕ) : Prop := margin r ≤ i ∧ i+1+margin r ≤ bins r
instance (r i : ℕ) : Decidable (Good r i) := by unfold Good;infer_instance

variable {r s i j k : ℕ}

theorem huge_one : 1 ≤ huge := size_one _
theorem huge_pos : 0 < huge := zero_lt_one.trans_le huge_one
theorem margin_pos (r : ℕ) : 0 < margin r := size_pos _
theorem margin_rpos (r : ℕ) : 0 < (margin r:ℝ) := Nat.cast_pos.mpr (margin_pos r)
theorem margin_one (r : ℕ) : 1 ≤ (margin r:ℝ) := size_one _
theorem loss_pos (r : ℕ) : 0 < edgeLoss r :=
  one_div_pos.mpr (mul_pos huge_pos (Nat.cast_pos.mpr (size_pos _)))

theorem loss_succ (r : ℕ) : edgeLoss (r+1) = edgeLoss r/2 := by
  rw [edgeLoss,edgeLoss,size_succ,Nat.cast_mul,Nat.cast_ofNat,div_div,mul_assoc]

theorem loss_eq (r : ℕ) : edgeLoss r = 1 / ((2:ℝ)^(55+r)) := by
  rw [edgeLoss,huge,sizeR,sizeR,pow_add]

theorem loss_small (r : ℕ) : edgeLoss r ≤ 1 := by
  rw [loss_eq]
  exact one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)

theorem margin_ratio (hr : 0 < r) :
    (bins r:ℝ) = huge*(size r:ℝ)*margin r := by
  rcases r with _|r
  · omega
  rw [bins_cast,bits,huge,margin,sizeR,sizeR,sizeR,← pow_add,← pow_add]
  congr 1
  omega

theorem lost (hr : 0 < r) : (margin r:ℝ)/bins r = edgeLoss r := by
  rw [margin_ratio hr,edgeLoss]
  have hm := margin_rpos r
  rw [mul_comm (huge * _),div_mul_eq_div_div,div_self hm.ne']

theorem margin_huge (r : ℕ) : (16:ℝ)*huge*size r*size (8*r+46) ≤ (margin r:ℝ) := by
  rw [huge,margin,sizeR,sizeR,sizeR,sizeR,show (16:ℝ) = 2^4 by norm_num,
    ← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem margin_big (r : ℕ) : (16:ℝ)*huge*size r ≤ (margin r:ℝ) :=
  (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) huge_pos.le)
    (Nat.cast_nonneg _)) (size_one (8*r+46))).trans (margin_huge r)

theorem smooth_budget (r : ℕ) : (size (8*r+46):ℝ)/margin r ≤ edgeLoss r/2 := by
  have hp : 0 < (size r:ℝ) := Nat.cast_pos.mpr (size_pos r)
  rw [edgeLoss,div_div,div_le_div_iff₀ (margin_rpos _) (mul_pos (mul_pos huge_pos hp) (by norm_num))]
  have hm := margin_huge r
  linarith only [hm,margin_rpos r]

theorem Good.lt (h : Good r i) : i < bins r := by unfold Good at h;omega
theorem Good.pos (h : Good r i) : 0 < i := (margin_pos r).trans_le h.1
theorem Good.many (h : Good r i) : (margin r:ℝ) ≤ i := Nat.cast_le.mpr h.1

def goodMean (r : ℕ) (F : ℕ → ℝ) := mean (bins r) (fun i => if Good r i then F i else 0)

theorem exceptional_count (r : ℕ) :
    ((range (bins r)).filter (fun i => ¬Good r i)).card ≤ 2*margin r := by
  let n := bins r
  let m := margin r
  have he : (range n).filter (fun i => ¬Good r i) ⊆ range m ∪ Ico (n-m) n := by
    intro i hi
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    have := mem_range.mp hi
    unfold Good at hg
    simp only [mem_union,mem_range,mem_Ico]
    unfold n m at *
    omega
  have hh := (card_le_card he).trans (card_union_le _ _)
  rw [card_range,Nat.card_Ico] at hh
  change ((range n).filter (fun i => ¬Good r i)).card ≤ 2*m
  omega

theorem goodMean_lower (hr : 0 < r) {F : ℕ → ℝ} (h : ∀ i < bins r, F i ≤ 1) :
    mean (bins r) F ≤ goodMean r F + 2*edgeLoss r := by
  have hp := bins_rpos r
  have hs : ∑ i ∈ range (bins r), F i ≤
      (∑ i ∈ range (bins r), if Good r i then F i else 0) +
        ∑ i ∈ range (bins r), if ¬Good r i then (1:ℝ) else 0 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    by_cases hh : Good r i
    · simp [hh]
    · simpa [hh] using h _ (mem_range.mp hi)
  rw [sum_boole] at hs
  have hh : (((range (bins r)).filter (fun i => ¬Good r i)).card:ℝ) ≤ 2*margin r := by
    exact_mod_cast exceptional_count r
  rw [← lost hr,← mul_div_assoc,goodMean,mean,mean,← add_div,div_le_div_iff_of_pos_right hp]
  exact hs.trans (add_le_add_right hh _)

theorem Good.ratio {x y : ℝ} (h : Good r i)
    (hx : rootAt r (bins r) i ≤ x) (hxy : x ≤ y) (hy : y ≤ rootAt r (bins r) (i+1)) :
    0 < y ∧ 1 - x/y ≤ 1/(margin r:ℝ) := by
  have hp := bins_rpos r
  have hr : 0 < step (bins r) i := div_pos (Nat.cast_pos.mpr h.pos) hp
  have hx' := (rad_p r hr).trans_le hx
  have hy' := hx'.trans_le hxy
  have h₁ := pow_le_pow_left₀ (rootAt_nn _ _ _) hx (size r)
  have h₂ := pow_le_pow_left₀ hy'.le hy (size r)
  rw [rootAt_pow,step] at h₁
  rw [rootAt_pow,step,Nat.cast_add,Nat.cast_one] at h₂
  have he : (i:ℝ)*(y^size r) ≤ ((i:ℝ)+1)*(x^size r) := by
    have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) i)
    have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (i:ℝ)+1 by positivity)
    rw [← mul_div_assoc] at h₃ h₄
    exact h₃.trans (by rw [mul_comm (i:ℝ)];exact h₄)
  have ht : (x/y)^size r ≤ x/y := pow_le_of_le_one (div_pos hx' hy').le
    ((div_le_one hy').mpr hxy) (size_pos _).ne'
  have hc : (i:ℝ) ≤ ((i:ℝ)+1)*(x/y) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ (i:ℝ)+1))
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hy' (size r))]
    exact he
  refine ⟨hy',?_⟩
  rw [le_div_iff₀ (margin_rpos _)]
  have hb := mul_le_mul_of_nonneg_left h.many (sub_nonneg.mpr ((div_le_one hy').mpr hxy))
  linarith only [hc,hb,(div_le_one hy').mpr hxy]

end
end Sorting.Tourney
