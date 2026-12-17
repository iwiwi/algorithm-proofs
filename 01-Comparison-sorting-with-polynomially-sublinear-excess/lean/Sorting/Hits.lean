module

public import Sorting.Tent

@[expose] public section

/-!
# Positive value for prescribed sets of coarse endpoints
-/

namespace Sorting.Tourney
noncomputable section
open Finset

def squareHits (n : ℕ) (x a δ : ℝ) :=
  (range n).filter fun i => a-4*δ/5 ≤ x*rootAt 1 n i ∧ x*rootAt 1 n i ≤ a+4*δ/5

variable {fresh : Bool} {n : ℕ} {x a δ : ℝ}

theorem square_count (hn : 0 < n) (hs : 1000 ≤ δ*n)
    (ha : leftEdge fresh ≤ a) (hA : a ≤ 85/100) (hx : 87/100 ≤ x) (hu : x ≤ 1)
    (hd : 0 < δ) (he : δ ≤ 1/1000) :
    (3*leftEdge fresh*δ)*n ≤ ((squareHits n x a δ).card:ℝ) := by
  have hp : 0 < x := by linarith only [hx]
  have ha₀ : 1/50 ≤ leftEdge fresh := by cases fresh <;> norm_num [leftEdge]
  have hp' : 0 < a-4*δ/5 := by linarith only [ha,ha₀,he]
  have ha' : 0 < a := by linarith only [ha,ha₀]
  have hN := Nat.cast_pos (α := ℝ) |>.mpr hn
  have h₁ : (a+4*δ/5)^2*n/x^2 < n := by
    rw [div_lt_iff₀ (by positivity),mul_comm (n:ℝ)]
    exact mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ (by linarith only [hx,hA,he]) (by positivity) (by decide)) hN
  have h₂ (i : ℕ) (hi : i < n) (hl : (a-4*δ/5)^2*n/x^2 ≤ i) (hh : (i:ℝ) ≤ (a+4*δ/5)^2*n/x^2) :
      i ∈ squareHits n x a δ := by
    rw [div_le_iff₀ (by positivity)] at hl
    rw [le_div_iff₀ (by positivity)] at hh
    have hnn := mul_nonneg hp.le (rootAt_nn 1 n i)
    refine mem_filter.mpr ⟨mem_range.mpr hi,?_⟩
    rw [← pow_le_pow_iff_left₀ hp'.le hnn (size_pos 1).ne',
      ← pow_le_pow_iff_left₀ hnn (by positivity) (size_pos 1).ne',
      mul_pow,rootAt_pow,step,← mul_div_assoc,le_div_iff₀ hN,div_le_iff₀ hN]
    rw [show size 1 = 2 from rfl,mul_comm (x^2)]
    exact ⟨hl,hh⟩
  apply le_trans _ (count_interval (by positivity) h₁ h₂)
  rw [← sub_div,le_sub_iff_add_le,le_div_iff₀ (by positivity)]
  have hh := pow_le_one₀ hp.le hu (n := 2)
  have hp₀ : 0 < leftEdge fresh := by linarith only [ha₀]
  have h₃ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 3*leftEdge fresh*δ*n+1 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right ha (mul_nonneg hd.le hN.le)
  have h₅ := mul_le_mul ha₀ hs (by norm_num) hp₀.le
  linarith only [h₃,h₄,h₅]

variable {α : Type} {u : Finset α} {f : α → ℝ}

theorem Garden.plentiful (h : Garden u f δ fresh) : Plentiful h.reward fresh := by
  obtain ⟨m,hm⟩ := exists_nat_ge (1000/δ)
  refine ⟨m,?_⟩
  intro n hn hp x hx hu
  have hs : 1000 ≤ δ*n := by
    rw [mul_comm]
    exact (div_le_iff₀ h.pos).mp (hm.trans (Nat.cast_le.mpr hn))
  let sets i := squareHits n x (f i) δ
  have hh (i) (hi : i ∈ u) : (3*leftEdge fresh*δ)*n ≤ ((sets i).card:ℝ) :=
    square_count hp hs (h.range i hi).1 (h.range i hi).2 hx hu h.pos h.small
  have hd : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ∀ k ∈ sets i, k ∉ sets j := by
    intro i hi j hj he k hk hl
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hk).2
    obtain ⟨h₃,h₄⟩ := (mem_filter.mp hl).2
    apply not_lt_of_ge (h.sep i hi j hj he)
    rw [abs_lt]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h.pos]
  have hf (i) (hi : i < n) : 0 ≤ h.reward (x*rootAt 1 n i) :=
    (h.test.unit _ ((show In01 x from ⟨by linarith only [hx],hu⟩).mul
      (rootAt_mem 1 hp hi.le))).1
  have ht (i) (hi : i ∈ u) (k) (hk : k ∈ sets i) :
      1/2 ≤ h.reward (x*rootAt 1 n k) := by
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hk).2
    apply le_trans _ (h.above hi _)
    apply peak_lower h.pos
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h.pos]
  apply le_trans _ (many_samples hp (by norm_num) hf sets
    (fun _ _ => filter_subset _ _) hh hd ht)
  have he := h.dense
  cases fresh <;> norm_num [abundance,density,leftEdge] at he ⊢ <;> linarith only [he]

end
end Sorting.Tourney
