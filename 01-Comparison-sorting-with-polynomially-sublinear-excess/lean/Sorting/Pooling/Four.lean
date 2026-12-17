module

public import Sorting.Pooling.Accessible

@[expose] public section

/-!
# Four consecutive scales give a uniform lower estimate
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


abbrev Power := Fin 41
def bins (q : Power) : ℕ := 2^q.val
def scales (l : ℝ) : Finset Power := univ.filter fun q => 1/4096 ≤ (bins q:ℝ)*l

theorem bins_pos (q : Power) : 0 < bins q := Nat.two_pow_pos _
theorem bins_p (q : Power) : 0 < (bins q:ℝ) := Nat.cast_pos.mpr (bins_pos _)
theorem bins_le (q : Power) : (bins q:ℝ) ≤ 2^40 := by
  unfold bins
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (by omega)

variable {c l D : ℝ}
theorem choose_scale (hc : 1/100 ≤ c) (hl : 1/10^11 ≤ l) (hu : l ≤ 1/10^8) :
    ∃ q : ℕ, q+3 < 41 ∧ min c (top/2)/2 ≤ (2:ℝ)^(q+3)*l ∧
      (2:ℝ)^(q+3)*l ≤ min c (top/2) := by
  let s := (range 41).filter fun q => (2:ℝ)^(q+3)*l ≤ min c (top/2)
  have hp : 0 ∈ s := mem_filter.mpr ⟨by simp,le_min (by norm_num;linarith only [hu,hc])
    (by norm_num [top];linarith only [hu])⟩
  have hn : s.Nonempty := ⟨0,hp⟩
  let q := s.max' hn
  have hh := (mem_filter.mp (max'_mem s hn)).2
  change (2:ℝ)^(q+3)*l ≤ _ at hh
  have hq : q+3 < 41 := by
    by_contra! hv
    have he := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hv)
      hl (by norm_num) (by positivity)
    have ht := hh.trans (min_le_right _ _)
    unfold top at ht
    linarith only [he,ht]
  refine ⟨q,hq,?_,hh⟩
  by_contra! hv
  have hs : q+1 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),by
    rw [show q+1+3 = q+3+1 by omega,pow_succ];linarith only [hv]⟩
  exact Nat.not_succ_le_self q (le_max' s (q+1) hs)

theorem pool_lower (hc : 1/100 ≤ c) (hc' : c ≤ top)
    (hl : 1/10^11 ≤ l) (hu : l ≤ 1/10^8) :
    shape c - 4/10^6 ≤ ∑ q ∈ scales l, quota c l (bins q) := by
  obtain ⟨q,hq,hd,h⟩ := choose_scale hc hl hu
  let a : Power := ⟨q+3,hq⟩
  let b : Power := ⟨q+2,by omega⟩
  let d : Power := ⟨q+1,by omega⟩
  let e : Power := ⟨q,by omega⟩
  let D := (2:ℝ)^(q+3)*l
  have h₀ : D = (bins a:ℝ)*l := by simp [D,bins,a]
  have h₁ : D/2 = (bins b:ℝ)*l := by simp [D,bins,b,pow_add];ring
  have h₂ : D/4 = (bins d:ℝ)*l := by simp [D,bins,d,pow_add];ring
  have h₃ : D/8 = (bins e:ℝ)*l := by simp [D,bins,e,pow_add];ring
  have hp : 1/200 ≤ D := le_trans (by norm_num : (1:ℝ)/200 ≤ (1/100)/2)
    ((div_le_div_of_nonneg_right (le_min hc (by norm_num [top])) (by norm_num)).trans hd)
  have hs : D ≤ top/2 := h.trans (min_le_right _ _)
  have hv : (0:ℝ) < l := by linarith only [hl]
  have hc₀ : 0 < c := by linarith only [hc]
  have hh := four_terms hc₀ hc' hd h
    (quota_term hv hu hc₀.le h₀ (by linarith only [hs,top_p]))
    (quota_term hv hu hc₀.le h₁ (by linarith only [hs,top_p]))
    (quota_term hv hu hc₀.le h₂ (by linarith only [hs,top_p]))
    (quota_term hv hu hc₀.le h₃ (by linarith only [hs,top_p]))
  have hi : ({a,b,d,e} : Finset Power) ⊆ scales l := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases hj with rfl|rfl|rfl|rfl <;> linarith only [h₀,h₁,h₂,h₃,hp]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => quota_nn hv.le _ _))
  have ha : a ∉ ({b,d,e} : Finset Power) := by simp [a,b,d,e]
  have hb : b ∉ ({d,e} : Finset Power) := by simp [b,d,e]
  have hf : d ∉ ({e} : Finset Power) := by simp [d,e]
  rw [sum_insert ha,sum_insert hb,sum_insert hf,sum_singleton]
  linarith only [hh]

end
end Sorting.Pooling.Fold
