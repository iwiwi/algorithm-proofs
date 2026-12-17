module

public import Sorting.Pooling.Lower
public import Sorting.Packing

@[expose] public section

/-!
# Counting the accessible outcomes of a dyadic subdivision
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


variable {l x y D r c t z : ℝ} {n : ℕ}

def sample (c l : ℝ) (j : ℕ) := c + ((j:ℝ)+1/2)*l
def allowed (c l x y : ℝ) (n : ℕ) :=
  (range n).filter fun j => x ≤ sample c l j ∧ sample c l j ≤ y

theorem sample_lo (hl : 0 ≤ l) (c : ℝ) (j : ℕ) : c ≤ sample c l j :=
  le_add_of_nonneg_right (by positivity)
theorem sample_hi (hl : 0 ≤ l) (c : ℝ) {j n : ℕ} (hj : j < n) :
    sample c l j ≤ c+n*l := by
  have hu := Nat.cast_le (α := ℝ) |>.mpr hj
  rw [Nat.cast_succ] at hu
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [hu]) hl)

theorem count (hl : 0 < l) (hx : c ≤ x) (hy : y ≤ c+n*l) :
    y-x-2*l ≤ ((allowed c l x y n).card:ℝ)*l := by
  let a := (x-c)/l-1/2
  let b := (y-c)/l-1/2
  have hu (j : ℤ) (hj : j ∈ lattice a b) :
      0 ≤ j ∧ (j:ℝ) < n ∧ x ≤ c+((j:ℝ)+1/2)*l ∧ c+((j:ℝ)+1/2)*l ≤ y := by
    obtain ⟨h₁,h₂⟩ := mem_lattice.mp hj
    rw [show a = (x-c)/l-1/2 from rfl,sub_le_iff_le_add,div_le_iff₀ hl] at h₁
    rw [show b = (y-c)/l-1/2 from rfl,le_sub_iff_add_le,le_div_iff₀ hl] at h₂
    have hp : 0 ≤ j := by
      by_contra! h
      have he : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      linarith only [hx,h₁,mul_le_mul_of_nonneg_right he hl.le,hl]
    exact ⟨hp,(mul_lt_mul_iff_of_pos_right hl).mp (by linarith only [h₂,hy,hl]),
      by linarith only [h₁],by linarith only [h₂]⟩
  have he : (lattice a b).card ≤ (allowed c l x y n).card := by
    apply card_le_card_of_injOn Int.toNat
    · intro j hj
      obtain ⟨hn,hv,h₁,h₂⟩ := hu j hj
      have hm : (j.toNat:ℝ) = j := by rw [←Int.cast_natCast,Int.toNat_of_nonneg hn]
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.cast_lt (α := ℝ) |>.mp (by rwa [hm])),
        by rw [sample,hm];exact ⟨h₁,h₂⟩⟩
    · intro j hj k hk hh
      have := (hu j hj).1
      have := (hu k hk).1
      change j.toNat = k.toNat at hh
      omega
  have hh := mul_le_mul_of_nonneg_right ((lattice_large a b).trans (Nat.cast_le.mpr he)) hl.le
  unfold a b at hh
  rw [sub_mul,sub_mul,sub_mul,sub_mul,div_mul_cancel₀ _ hl.ne',div_mul_cancel₀ _ hl.ne'] at hh
  linarith only [hh,hl]

def eligible (D v : ℝ) := 2*D+1/10^10 ≤ v ∧ v ≤ top
instance (D v : ℝ) : Decidable (eligible D v) := by unfold eligible;infer_instance

def piece (D l v : ℝ) := if eligible D v then 4*D*l/v else 0
def quota (c l : ℝ) (n : ℕ) :=
  ∑ j ∈ range n, piece (n*l) l (sample c l j)

theorem piece_nn (hd : 0 ≤ D) (hl : 0 ≤ l) (v : ℝ) : 0 ≤ piece D l v := by
  unfold piece
  split
  next h => exact div_nonneg (by positivity) (by linarith only [h.1,hd])
  next => exact le_rfl

theorem quota_nn (hl : 0 ≤ l) (c : ℝ) (n : ℕ) : 0 ≤ quota c l n :=
  sum_nonneg fun _ _ => piece_nn (by positivity) hl _


theorem quantity (hl : 0 < l) (hl' : l ≤ 1/10^8) (hd : D = (n:ℝ)*l)
    (hy : D ≤ y) (h₀ : min (c+D) top ≤ y)
    (h₁ : z ≤ D) (h₂ : z ≤ c-D) (h₃ : z ≤ top-c) (h₄ : z ≤ top-2*D) :
    4*D*z ≤ (quota c l n + 1/10^6)*y := by
  have hp : 0 ≤ D := hd ▸ (by positivity : 0 ≤ (n:ℝ)*l)
  let a := max c (2*D+1/10^10)
  let b := min (c+D) top
  let s := allowed c l a b n
  have ha : c ≤ a := le_max_left _ _
  have hb : b ≤ c+n*l := by rw [←hd];exact min_le_left _ _
  have he : z-1/10^10 ≤ b-a := by
    rw [le_sub_iff_add_le]
    unfold a b
    rw [add_max]
    exact le_min (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  have hs : z-1/10^6/4 ≤ s.card*l := by
    apply le_trans _ (count hl ha hb)
    linarith only [hl',he]
  have hv : (s.card:ℝ)*(4*D*l) ≤ (quota c l n)*y := by
    rw [quota,sum_mul,←hd]
    have hsub : s ⊆ range n := filter_subset _ _
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
      mul_nonneg (piece_nn hp hl.le _) (hp.trans hy)))
    apply size_le_sum
    intro j hj
    obtain ⟨_,h,h'⟩ := mem_filter.mp hj
    have hw : eligible D (sample c l j) :=
      ⟨(le_max_right _ _).trans h,h'.trans (min_le_right _ _)⟩
    have hj' : 0 < sample c l j := by linarith only [hw.1,hp]
    rw [piece,ite_eq_left hw]
    exact (div_mul_cancel₀ _ hj'.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (h'.trans h₀) (by positivity))
  linarith only [hy,hv,mul_le_mul_of_nonneg_left hs hp]

theorem quota_term (hl : 0 < l) (hl' : l ≤ 1/10^8) (hc : 0 ≤ c)
    (hd : D = (n:ℝ)*l) (hu : D ≤ top) :
    Term c D (quota c l n + 1/10^6) := by
  refine ⟨add_nonneg (quota_nn hl.le c n) (by norm_num),?_⟩
  intro z h₁ h₂ h₃ h₄
  exact ⟨quantity hl hl' hd (le_add_of_nonneg_left hc) (min_le_left _ _) h₁ h₂ h₃ h₄,
    quantity hl hl' hd hu (min_le_right _ _) h₁ h₂ h₃ h₄⟩


end
end Sorting.Pooling.Fold
