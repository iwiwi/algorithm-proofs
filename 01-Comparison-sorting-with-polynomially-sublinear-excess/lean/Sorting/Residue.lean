module

public import Sorting.Packing

@[expose] public section

/-!
# Phase windows for a finite grid of spacings
-/

namespace Sorting.Lines
noncomputable section
open Finset

def speeds (H : ℕ) := Ico (2*H) (3*H)
def phases (H : ℕ) := Ico (0:ℤ) H
def res (H : ℕ) (x : ℝ) (k : ℕ) : ℤ := (⌊x⌋ + k) % H
def window (H J : ℕ) (x : ℝ) := (range J).image (res H x)
def hit (H J : ℕ) (x : ℝ) (a : ℤ) : ℝ := if a ∈ window H J x then 1 else 0

def overlap (H J : ℕ) (x y : ℝ) :=
  ∑ i ∈ speeds H, ∑ a ∈ phases H, hit H J (i*x) a * hit H J (i*y) a

variable {H J i k l : ℕ} {x y : ℝ} {a : ℤ}

@[simp] theorem speeds_card (H : ℕ) : (speeds H).card = H := by
  rw [speeds,Nat.card_Ico];omega
@[simp] theorem phases_card (H : ℕ) : (phases H).card = H := by
  simp [phases,Int.card_Ico]
theorem speeds_mem (hi : i ∈ speeds H) : 2*(H:ℝ) ≤ i ∧ (i:ℝ) < 3*H := by
  rw [speeds,mem_Ico] at hi
  exact_mod_cast hi

theorem res_inj (hj : J ≤ H) (x : ℝ) : Set.InjOn (res H x) ↑(range J) := by
  intro k hk l hl he
  have hk' := (mem_range.mp hk).trans_le hj
  have hl' := (mem_range.mp hl).trans_le hj
  have hh : (k:ℤ) % H = (l:ℤ) % H :=
    Int.ModEq.add_left_cancel (Int.ModEq.refl ⌊x⌋) he
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at hh
  omega

theorem res_rel (he : res H x k = res H y l) :
    ∃ z : ℤ, y-x-1 ≤ (H:ℝ)*z + (k:ℝ)-l ∧ (H:ℝ)*z + (k:ℝ)-l ≤ y-x+1 := by
  obtain ⟨z,hz⟩ := Int.ModEq.dvd (show Int.ModEq H (⌊x⌋+k) (⌊y⌋+l) from he)
  have hv : (⌊y⌋:ℝ)+l - ((⌊x⌋:ℝ)+k) = (H:ℝ)*z := by exact_mod_cast hz
  refine ⟨z,?_⟩
  constructor <;> linarith only [hv,Int.floor_le y,Int.floor_le x,
    Int.lt_floor_add_one x,Int.lt_floor_add_one y]

theorem window_card (hj : J ≤ H) (x : ℝ) : (window H J x).card = J := by
  rw [window,card_image_iff.mpr (res_inj hj x),card_range]

theorem window_sub (hH : 0 < H) (J : ℕ) (x : ℝ) : window H J x ⊆ phases H := by
  intro a ha
  obtain ⟨k,_,rfl⟩ := mem_image.mp ha
  have hp : (0:ℤ) < H := by exact_mod_cast hH
  exact mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩

theorem hit_mem (H J : ℕ) (x : ℝ) (a : ℤ) : In01 (hit H J x a) := by
  unfold hit
  split <;> constructor <;> norm_num

theorem hit_mass (hH : 0 < H) (hj : J ≤ H) (x : ℝ) :
    ∑ a ∈ phases H, hit H J x a = (J:ℝ) := by
  simp only [hit,sum_ite_mem,inter_eq_right.mpr (window_sub hH J x),sum_const,
    nsmul_eq_mul,mul_one,window_card hj]

theorem weighted_hit (hH : 0 < H) (hj : J ≤ H) (x : ℝ) (F : ℤ → ℝ) :
    ∑ a ∈ phases H, hit H J x a * F a = ∑ k ∈ range J, F (res H x k) := by
  simp only [hit,ite_mul,one_mul,zero_mul,sum_ite_mem,
    inter_eq_right.mpr (window_sub hH J x)]
  exact sum_image (f := F) (res_inj hj x)

theorem overlap_comm (H J : ℕ) (x y : ℝ) : overlap H J x y = overlap H J y x := by
  unfold overlap
  simp_rw [mul_comm (hit H J (_*x) _)]

theorem overlap_diagonal (hH : 0 < H) (hj : J ≤ H) (x : ℝ) :
    overlap H J x x ≤ (H:ℝ)*J := by
  unfold overlap
  apply le_trans _ (show ((speeds H).card:ℝ)*J ≤ H*(J:ℝ) from by simp)
  apply sum_le_size
  intro i _
  rw [← hit_mass hH hj (i*x)]
  apply sum_le_sum
  intro a _
  exact mul_le_of_le_one_left (hit_mem _ _ _ _).1 (hit_mem _ _ _ _).2

end
end Sorting.Lines
