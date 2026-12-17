module

public import Sorting.Residue

@[expose] public section

/-!
# Counting pairs of hits with the same phase

One residue in the first window is fixed. Possible coincidences lie
in the union of explicitly bounded intervals of integer speeds.
-/

namespace Sorting.Lines
noncomputable section
open Finset

variable {H J i k : ℕ} {x y d ε : ℝ}

def strip (H J k : ℕ) (d : ℝ) (z : ℤ) := (speeds H).filter fun i : ℕ =>
  (H:ℝ)*z+k-J-1 ≤ i*d ∧ (i:ℝ)*d ≤ H*(z:ℝ)+k+1

theorem strip_size (H J k : ℕ) (hd : 0 < d) (z : ℤ) :
    ((strip H J k d z).card:ℝ) ≤ ((J:ℝ)+2)/d+1 := by
  let a := (H:ℝ)*z+k-J-1
  let b := (H:ℝ)*z+k+1
  have he : a/d ≤ b/d := div_le_div_of_nonneg_right
    (by unfold a b;linarith only [Nat.cast_nonneg (α := ℝ) J]) hd.le
  have hh (i) (hi : i ∈ strip H J k d z) : a/d ≤ i ∧ (i:ℝ) ≤ b/d :=
    ⟨(div_le_iff₀ hd).mpr (mem_filter.mp hi).2.1,(le_div_iff₀ hd).mpr (mem_filter.mp hi).2.2⟩
  apply (count_naturals he hh).trans
  unfold a b
  exact le_of_eq (by ring)

theorem strip_cover (hH : 0 < H) (hj : J ≤ H) (hd : 0 < y-x)
    (hk : k < J) (hi : i ∈ speeds H)
    (he : res H (i*x) k ∈ window H J (i*y)) :
    ∃ z ∈ lattice (2*(y-x)-2) (3*(y-x)+2), i ∈ strip H J k (y-x) z := by
  obtain ⟨l,hl,h⟩ := mem_image.mp he
  obtain ⟨z,ha,hb⟩ := res_rel h.symm
  have hk' := Nat.cast_lt (α := ℝ) |>.mpr hk
  have hl' := Nat.cast_lt (α := ℝ) |>.mpr (mem_range.mp hl)
  have hn := Nat.cast_le (α := ℝ) |>.mpr hj
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hp' : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hn₁ := Nat.cast_nonneg (α := ℝ) l
  have hn₂ := Nat.cast_nonneg (α := ℝ) k
  obtain ⟨hi₁,hi₂⟩ := speeds_mem hi
  refine ⟨z,mem_lattice.mpr ⟨?_,?_⟩,mem_filter.mpr ⟨hi,?_,?_⟩⟩
  · apply (mul_le_mul_iff_of_pos_left hp).mp
    linarith only [ha,mul_le_mul_of_nonneg_right hi₁ hd.le,hp',hk',hn,hn₁]
  · apply (mul_le_mul_iff_of_pos_left hp).mp
    linarith only [hb,mul_le_mul_of_nonneg_right hi₂.le hd.le,hp',hl',hn,hn₂]
  · linarith only [hb,hl']
  · linarith only [ha,hn₁]

theorem overlaps_one (hH : 0 < H) (hj : J ≤ H) (hd : 0 < y-x)
    (hk : k < J) :
    ∑ i ∈ speeds H, hit H J (i*y) (res H (i*x) k) ≤
      (y-x+5)*(((J:ℝ)+2)/(y-x)+1) := by
  unfold hit
  rw [sum_boole]
  have hh := lattice_size (show 2*(y-x)-2 ≤ 3*(y-x)+2 by linarith only [hd])
  apply le_trans _ (mul_le_mul_of_nonneg_right (show ((lattice (2*(y-x)-2)
    (3*(y-x)+2)).card:ℝ) ≤ y-x+5 by linarith only [hh]) (by positivity))
  apply card_cover (w := strip H J k (y-x))
  · intro i hi
    exact strip_cover hH hj hd hk (mem_filter.mp hi).1 (mem_filter.mp hi).2
  · exact fun z _ => strip_size H J k hd z

theorem overlaps (hH : 0 < H) (hj : J ≤ H) (hd : 0 < y-x) :
    overlap H J x y ≤ (J:ℝ)*((y-x+5)*(((J:ℝ)+2)/(y-x)+1)) := by
  simp only [overlap,weighted_hit hH hj]
  rw [sum_comm]
  simpa only [card_range] using sum_le_size (s := range J)
    (fun k hk => overlaps_one hH hj hd (mem_range.mp hk))

theorem collision_bound (hH : 0 < H) (hj : J ≤ H) (hε : In01 ε)
    (hd : 0 < y-x) (hl : 5 ≤ ε*(y-x)) (hu : y-x+2 ≤ ε*J) :
    overlap H J x y ≤ (1+3*ε)*(J:ℝ)^2 := by
  have hJ := Nat.cast_nonneg (α := ℝ) J
  have ha : y-x+5 ≤ (1+ε)*(y-x) := by linarith only [hl]
  have hb : ((J:ℝ)+2)/(y-x)+1 ≤ (1+ε)*J/(y-x) := by
    rw [le_div_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne']
    linarith only [hu]
  have hp := hε.1
  have hh := mul_le_mul ha hb (by positivity) (by positivity)
  have hc := mul_le_mul_of_nonneg_left hh hJ
  rw [← mul_div_assoc,mul_right_comm (1+ε) (y-x),mul_div_cancel_right₀ _ hd.ne'] at hc
  apply (overlaps hH hj hd).trans
  have he := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp hε.2) (sq_nonneg (J:ℝ))
  linarith only [hc,he]

theorem collision_abs (hH : 0 < H) (hj : J ≤ H) (hε : In01 ε)
    (hl : 5 ≤ ε*|x-y|) (hu : |x-y|+2 ≤ ε*J) :
    overlap H J x y ≤ (1+3*ε)*(J:ℝ)^2 := by
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)] at hl hu
    exact collision_bound hH hj hε (sub_pos.mpr h) hl hu
  · norm_num [h] at hl
  · rw [abs_of_pos (sub_pos.mpr h)] at hl hu
    rw [overlap_comm]
    exact collision_bound hH hj hε (sub_pos.mpr h) hl hu

end
end Sorting.Lines
