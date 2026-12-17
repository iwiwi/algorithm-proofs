module

public import Sorting.Packing

@[expose] public section

/-!
# Counting and selecting projections of finite sets
-/

namespace Sorting
noncomputable section
open Finset
open scoped Classical

variable {α β γ : Type} {u s : Finset α} {f w : α → ℝ} {m n : ℕ} {x y a b d : ℝ}

/-- Greedy packing, stated with a covering property. -/
theorem select_spaced (u : Finset α) (f : α → ℝ) (hd : 0 < d) :
    ∃ t ⊆ u, Spaced t f d ∧ ∀ i ∈ u, ∃ j ∈ t, |f i - f j| < d := by
  let c := u.powerset.filter fun t => Spaced t f d
  have hc : (∅ : Finset α) ∈ c := mem_filter.mpr ⟨by simp,by simp [Spaced]⟩
  obtain ⟨t,ht,hm⟩ := c.exists_max_image card ⟨_,hc⟩
  obtain ⟨hs,hf⟩ := mem_filter.mp ht
  have hh := mem_powerset.mp hs
  refine ⟨t,hh,hf,?_⟩
  intro i hi
  by_contra! he
  have hn : i ∉ t := by
    intro h
    have := he i h
    rw [sub_self,abs_zero] at this
    exact not_le_of_gt hd this
  have ht' : insert i t ∈ c := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hh),?_⟩
    intro j hj k hk hjk
    rcases mem_insert.mp hj with h|h <;> rcases mem_insert.mp hk with h'|h'
    · exact (hjk (h.trans h'.symm)).elim
    · rw [h];exact he k h'
    · rw [h',abs_sub_comm];exact he j h
    · exact hf j h k h' hjk
  have hv := hm _ ht'
  rw [card_insert_of_notMem hn] at hv
  omega

def tile (m : ℕ) (x : ℝ) := ⌊(m:ℝ)*x⌋₊
def projection (u : Finset α) (f : α → ℝ) (m : ℕ) := u.image (fun i => tile m (f i))

theorem tile_range (hm : 0 < m) (hx : 0 ≤ x) (hu : x < 1) : tile m x ∈ range m := by
  rw [mem_range,tile,Nat.floor_lt (by positivity)]
  exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr hm) hu

theorem tile_le (hx : 0 ≤ x) (m : ℕ) : (tile m x:ℝ) ≤ m*x := Nat.floor_le (by positivity)
theorem tile_gt (x : ℝ) (m : ℕ) : (m:ℝ)*x < tile m x+1 := Nat.lt_floor_add_one _

theorem tile_close (hm : 0 < m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : tile m x = tile m y) : |x-y| ≤ 1/m := by
  have h := tile_le hx m
  have hh := tile_gt x m
  rw [he] at h hh
  rw [abs_le,neg_div',le_div_iff₀ (Nat.cast_pos.mpr hm),div_le_iff₀ (Nat.cast_pos.mpr hm)]
  constructor <;> linarith only [h,hh,tile_le hy m,tile_gt y m]

theorem tile_eq {i : ℕ} (h : (i:ℝ) ≤ m*x) (h' : m*x < (i:ℝ)+1) : tile m x = i := by
  apply Nat.le_antisymm
  · have hp := (Nat.cast_nonneg i).trans h
    apply Nat.le_of_lt_succ
    rw [tile,Nat.floor_lt hp,Nat.cast_succ]
    exact h'
  · exact Nat.le_floor h

theorem projection_mono (h : s ⊆ u) (f : α → ℝ) (m : ℕ) :
    projection s f m ⊆ projection u f m := image_mono _ h

theorem projection_le (hm : 0 < m) (hh : ∀ i ∈ s, 0 ≤ f i ∧ f i < 1) :
    (projection s f m).card ≤ m := by
  apply le_trans _ (card_range m).le
  apply card_le_card
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact tile_range hm (hh x hx).1 (hh x hx).2

theorem projection_bound (ha : a ≤ b) (m : ℕ)
    (hh : ∀ i ∈ s, 0 ≤ f i ∧ a ≤ f i ∧ f i ≤ b) :
    ((projection s f m).card:ℝ) ≤ (m:ℝ)*(b-a)+2 := by
  have he : m*a-1 ≤ (m:ℝ)*b := by
    linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) m)]
  have hv (i : ℕ) (hi : i ∈ projection s f m) : m*a-1 ≤ (i:ℝ) ∧ (i:ℝ) ≤ m*b := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨hl,hb,hc⟩ := hh x hx
    exact ⟨by linarith only [tile_gt (f x) m,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) m)],
      (tile_le hl m).trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))⟩
  apply (count_naturals he hv).trans
  exact le_of_eq (by ring)

theorem projection_inside (hm : 0 < m) (hn : m = n ∨ 10*m ≤ n) {k : ℕ}
    (hh : ∀ i ∈ s, 0 ≤ f i ∧ tile m (f i) = k) :
    ((projection s f n).card:ℝ)*m ≤ (6/5)*n := by
  rcases hn with rfl|hn
  · have hs : projection s f m ⊆ {k} := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact mem_singleton.mpr (hh i hi).2
    have he : ((projection s f m).card:ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card hs).trans (card_singleton _).le
    exact mul_le_mul_of_nonneg_right (he.trans (by norm_num)) (Nat.cast_nonneg _)

  have hp := Nat.cast_pos (α := ℝ) |>.mpr hm
  have h₁ : (k:ℝ)/m ≤ ((k:ℝ)+1)/m :=
    div_le_div_of_nonneg_right (by linarith) hp.le
  have he := projection_bound (s := s) (f := f) h₁ n (by
    intro i hi
    obtain ⟨hv,ht⟩ := hh i hi
    rw [← ht,div_le_iff₀ hp,le_div_iff₀ hp,mul_comm (f i)]
    exact ⟨hv,tile_le hv m,(tile_gt _ _).le⟩)
  have h₂ := mul_le_mul_of_nonneg_right he hp.le
  rw [add_mul,mul_assoc,sub_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne'] at h₂
  have hh' : 10*(m:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [h₂,hh']

end
end Sorting
