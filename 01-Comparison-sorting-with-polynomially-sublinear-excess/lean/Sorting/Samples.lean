module

public import Sorting.Scatter
public import Sorting.Star

@[expose] public section

/-!
# Lower bounds from disjoint sets of samples
-/

namespace Sorting
noncomputable section
open Finset
open scoped Classical

variable {α : Type} {u : Finset α} {s : Finset ℕ} {n : ℕ} {F : ℕ → ℝ}
  {a b c r : ℝ}

theorem count_interval (ha : 0 ≤ a) (hb : b < n)
    (h : ∀ i < n, a ≤ (i:ℝ) → (i:ℝ) ≤ b → i ∈ s) :
    b-a-1 ≤ (s.card:ℝ) := by
  have hn : ∀ z ∈ lattice a b, 0 ≤ z :=
    fun _ hz => Int.cast_nonneg_iff.mp (ha.trans (mem_lattice.mp hz).1)
  have hh : (lattice a b).card ≤ s.card := by
    apply card_le_card_of_injOn Int.toNat
    · intro z hz
      have he : (z.toNat:ℝ) = z := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (hn _ hz)]
      have hl := mem_lattice.mp hz
      exact h _ (Nat.cast_lt.mp (he.le.trans_lt (hl.2.trans_lt hb)))
        (hl.1.trans he.ge) (he.le.trans hl.2)
    · intro i hi j hj he
      exact (Int.toNat_of_nonneg (hn i hi)).symm.trans
        ((congrArg (fun n : ℕ => (n:ℤ)) he).trans (Int.toNat_of_nonneg (hn j hj)))
  exact (lattice_large a b).trans (Nat.cast_le.mpr hh)

theorem many_samples (hn : 0 < n) (hc : 0 ≤ c) (hf : ∀ i < n, 0 ≤ F i)
    (sets : α → Finset ℕ) (hs : ∀ j ∈ u, sets j ⊆ range n)
    (hh : ∀ j ∈ u, r*n ≤ ((sets j).card:ℝ))
    (hd : ∀ j ∈ u, ∀ k ∈ u, j ≠ k → ∀ i ∈ sets j, i ∉ sets k)
    (ht : ∀ j ∈ u, ∀ i ∈ sets j, c ≤ F i) :
    u.card*r*c ≤ mean n F := by
  have hu : u.biUnion sets ⊆ range n := by
    intro i hi
    obtain ⟨j,hj,hi'⟩ := mem_biUnion.mp hi
    exact hs j hj hi'
  have he : Set.PairwiseDisjoint (↑u) sets :=
    fun j hj k hk hjk => disjoint_left.mpr (fun _ hi => hd _ hj _ hk hjk _ hi)
  rw [mean,le_div_iff₀ (Nat.cast_pos.mpr hn)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (fun i hi _ => hf i (mem_range.mp hi)))
  rw [sum_biUnion he,show (u.card:ℝ)*r*c*n = u.card*(r*n*c) by ring]
  apply size_le_sum
  intro j hj
  exact (mul_le_mul_of_nonneg_right (hh j hj) hc).trans (size_le_sum (ht j hj))

namespace Jitter
variable {L K R j : ℕ} {t : Span}

def samples (t : Span) (K L j : ℕ) :=
  (range K).filter fun i => tile L (node t K i) = j

theorem sample_count (hk : 0 < K) (hl : 0 < L) (_hr : 0 < R)
    (hp : 4*(L:ℝ) ≤ R*(K:ℝ)) (hw : R*t.len ≤ 1/2)
    (ha : t.lo ≤ (j:ℝ)/L) (hb : ((j:ℝ)+1)/L ≤ t.hi) :
    ((3*(R:ℝ))/(2*L))*K ≤ ((samples t K L j).card:ℝ) := by
  let a := (((j:ℝ)+1/16)/L - t.lo)*(K:ℝ)/t.len - 1/2
  let b := (((j:ℝ)+15/16)/L - t.lo)*(K:ℝ)/t.len - 1/2
  have hK := Nat.cast_pos (α := ℝ) |>.mpr hk
  have hL := Nat.cast_pos (α := ℝ) |>.mpr hl
  have hw' : (L:ℝ)*t.len ≤ K/8 := by
    have h₁ := mul_le_mul_of_nonneg_right hw hK.le
    have h₂ := mul_le_mul_of_nonneg_right hp t.pos.le
    linarith only [h₁,h₂]
  have hlo : 0 ≤ a := by
    rw [le_div_iff₀ hL] at ha
    unfold a
    rw [sub_nonneg,le_div_iff₀ t.pos,sub_mul,div_mul_eq_mul_div ((j:ℝ)+1/16),le_sub_iff_add_le,
      le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_right ha hK.le,hw',hK]
  have hhi : b < (K:ℝ) := by
    rw [div_le_iff₀ hL] at hb
    unfold b
    rw [sub_lt_iff_lt_add,div_lt_iff₀ t.pos,sub_mul,div_mul_eq_mul_div,sub_lt_iff_lt_add,
      div_lt_iff₀ hL,Span.len]
    linarith only [mul_le_mul_of_nonneg_right hb hK.le,hK,
      mul_pos hL (sub_pos.mpr t.lt)]
  have hmem (i) (hi : i < K) (hx : a ≤ (i:ℝ)) (hy : (i:ℝ) ≤ b) :
      i ∈ samples t K L j := by
    unfold a at hx
    unfold b at hy
    rw [sub_le_iff_le_add,div_le_iff₀ t.pos,sub_mul,div_mul_eq_mul_div,sub_le_iff_le_add,
      div_le_iff₀ hL] at hx
    rw [le_sub_iff_add_le,le_div_iff₀ t.pos,sub_mul,div_mul_eq_mul_div,le_sub_iff_add_le,
      le_div_iff₀ hL] at hy
    refine mem_filter.mpr ⟨mem_range.mpr hi,tile_eq ?_ ?_⟩ <;>
      unfold node <;> rw [div_mul_eq_mul_div,mul_add,← mul_div_assoc]
    · rw [← sub_le_iff_le_add',le_div_iff₀ hK]
      linarith only [hx,hK]
    · rw [← lt_sub_iff_add_lt',div_lt_iff₀ hK]
      linarith only [hy,hK]
  apply le_trans _ (count_interval hlo hhi hmem)
  unfold a b
  rw [div_mul_eq_mul_div,sub_sub_sub_cancel_right,← sub_div,← sub_mul,
    sub_sub_sub_cancel_right,← sub_div,div_mul_eq_mul_div,div_div,
    le_sub_iff_add_le]
  have ht := t.pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hw hK.le,hw',hK]

end Jitter
end
end Sorting
