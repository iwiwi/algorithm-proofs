module

public import Sorting.Samples

@[expose] public section

/-!
# Dense requests in a single slot
-/

namespace Sorting.Jitter
noncomputable section
open Finset
open scoped Classical

variable {α β : Type} {K L R m : ℕ} {x q ν : ℝ} {s : Span}
  {u : Finset α} {f w : α → ℝ} {i : α}

def request (u : Finset α) (f w : α → ℝ) (L p m : ℕ) (i : α) (x : ℝ) :=
  tile L x ∈ projection (patchOf u f w p m i) f L

theorem request_key (h : request u f w L R m i x) :
    ∃ j ∈ u, tile R (f j) = tile R (f i) ∧ tile m (w j) = tile m (w i) ∧
      tile L (f j) = tile L x := by
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  obtain ⟨hj',h₁,h₂⟩ := mem_patch.mp hj
  exact ⟨j,hj',h₁,h₂,he⟩

theorem tile_inside (hr : 0 < R) (hl : 100*R ≤ L)
    (hw : 1/3 ≤ (R:ℝ)*s.len) (hx : 0 ≤ x) (he : |x-s.mid| ≤ 5/(32*R)) :
    s.lo ≤ (tile L x:ℝ)/L ∧ ((tile L x:ℝ)+1)/L ≤ s.hi := by
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv : 1/(L:ℝ) ≤ 1/(100*R) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hl)
  have ha : x - 1/L ≤ (tile L x:ℝ)/L := by
    rw [le_div_iff₀ hL,sub_mul,div_mul_cancel₀ _ hL.ne']
    linarith only [tile_gt x L]
  have hb : ((tile L x:ℝ)+1)/L ≤ x+1/L := by
    rw [div_le_iff₀ hL,add_mul,div_mul_cancel₀ _ hL.ne']
    linarith only [tile_le hx L]
  rw [abs_sub_le_iff] at he
  rw [div_mul_eq_div_div,Span.mid] at he
  rw [le_div_iff₀ hR,le_div_iff₀ hR] at he
  rw [div_mul_eq_div_div] at hv
  have hu := (le_div_iff₀ hR).mp hv
  rw [Span.len] at hw
  constructor
  · apply le_trans _ ha
    apply (mul_le_mul_iff_of_pos_right hR).mp
    linarith only [he.2,hw,hu]
  · apply hb.trans
    apply (mul_le_mul_iff_of_pos_right hR).mp
    linarith only [he.1,hw,hu]

theorem requested (hr : 0 < R) (hl : 100*R ≤ L) (hk : 0 < K)
    (hp : 4*(L:ℝ) ≤ R*(K:ℝ)) (hw : 1/3 ≤ (R:ℝ)*s.len) (hw' : (R:ℝ)*s.len ≤ 1/2)
    (hf : Full u f w L (24*R) m i)
    (he : ∀ j ∈ patchOf u f w (24*R) m i, 0 ≤ f j ∧ |f j-s.mid| ≤ 5/(32*R)) :
    1/5200 ≤ mean K (wanted s K (request u f w L (24*R) m i)) := by
  let T := projection (patchOf u f w (24*R) m i) f L
  let W := request u f w L (24*R) m i
  have hL : 0 < L := by omega
  have hh (k) (hk' : k ∈ T) : (3*(R:ℝ)/(2*L))*K ≤ ((samples s K L k).card:ℝ) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk'
    obtain ⟨ha,hb⟩ := tile_inside hr hl hw (he j hj).1 (he j hj).2
    exact sample_count hk hL hr hp hw' ha hb
  have hd : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → ∀ i ∈ samples s K L j, i ∉ samples s K L k := by
    intro j _ k _ hjk i hi h'
    exact hjk ((mem_filter.mp hi).2.symm.trans (mem_filter.mp h').2)
  have hv (j) (hj : j ∈ T) (i) (hi : i ∈ samples s K L j) : 1 ≤ wanted s K W i := by
    have ht : W (node s K i) := by
      unfold W request
      rw [(mem_filter.mp hi).2]
      exact hj
    rw [wanted,ite_eq_left ht]
  apply le_trans _ (many_samples hk (by norm_num : (0:ℝ) ≤ 1)
    (fun i _ => (want_mem s K W i).1) (samples s K L)
    (fun _ _ => filter_subset _ _) hh hd hv)
  change (L:ℝ) ≤ 320*↑(24*R : ℕ)*(T.card:ℝ) at hf
  rw [Nat.cast_mul,Nat.cast_ofNat] at hf
  rw [mul_one,← mul_div_assoc,div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [hf,Nat.cast_nonneg (α := ℝ) L]

end
end Sorting.Jitter
