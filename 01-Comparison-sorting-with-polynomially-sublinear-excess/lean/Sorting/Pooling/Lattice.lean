module

public import Sorting.Packing

@[expose] public section

/-!
# Uniform finite lattices in the unit interval
-/

namespace Sorting.Pooling
open Finset

noncomputable section


def Aligned (h x : ℝ) := ∃ k : ℤ, x = (k:ℝ)*h

structure Pt (h : ℝ) where
  idx : Fin ⌈1/h⌉₊

noncomputable instance (h : ℝ) : Fintype (Pt h) :=
  Fintype.ofEquiv (Fin ⌈1/h⌉₊) ⟨Pt.mk,Pt.idx,fun _ => rfl,fun _ => rfl⟩


variable {h : ℝ}

namespace Aligned
variable {x y : ℝ}
theorem add (u : Aligned h x) (v : Aligned h y) : Aligned h (x+y) := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := v
  exact ⟨i+j,by rw [Int.cast_add,add_mul]⟩

theorem sub (u : Aligned h x) (v : Aligned h y) : Aligned h (x-y) := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := v
  exact ⟨i-j,by rw [Int.cast_sub,sub_mul]⟩

theorem mul (u : Aligned h x) (j : ℕ) : Aligned h (j*x) := by
  obtain ⟨i,rfl⟩ := u
  exact ⟨j*i,by rw [Int.cast_mul,Int.cast_natCast,mul_assoc]⟩

theorem refine {j : ℕ} (u : Aligned ((j:ℝ)*h) x) : Aligned h x := by
  obtain ⟨i,rfl⟩ := u
  exact ⟨i*j,by rw [Int.cast_mul,Int.cast_natCast,mul_assoc]⟩
end Aligned

namespace Pt

noncomputable def x (p : Pt h) := (p.idx.val:ℝ)*h

theorem aligned (p : Pt h) : Aligned h p.x := ⟨p.idx.val,by rw [Int.cast_natCast];rfl⟩

theorem nn (p : Pt h) (hh : 0 < h) : 0 ≤ p.x := mul_nonneg (Nat.cast_nonneg _) hh.le

theorem lt (p : Pt h) (hh : 0 < h) : p.x < 1 :=
  (lt_div_iff₀ hh).mp (Nat.lt_ceil.mp p.idx.isLt)

theorem ext {p q : Pt h} (hh : 0 < h) (he : p.x = q.x) : p = q := by
  have hi : p.idx.val = q.idx.val := Nat.cast_injective (mul_right_cancel₀ hh.ne' he)
  cases p;cases q
  exact congrArg Pt.mk (Fin.ext hi)

theorem distance {p q : Pt h} (hh : 0 < h) (hne : p ≠ q) :
    p.x+h ≤ q.x ∨ q.x+h ≤ p.x := by
  have hi : p.idx.val ≠ q.idx.val := fun he =>
    hne (ext hh (by simp only [x,he]))
  rcases lt_or_gt_of_ne hi with ht|ht
  · left
    have hu := Nat.cast_le (α := ℝ) |>.mpr ht
    rw [Nat.cast_succ] at hu
    unfold x
    linarith only [mul_le_mul_of_nonneg_right hu hh.le]
  · right
    have hu := Nat.cast_le (α := ℝ) |>.mpr ht
    rw [Nat.cast_succ] at hu
    unfold x
    linarith only [mul_le_mul_of_nonneg_right hu hh.le]

theorem count : Fintype.card (Pt h) = ⌈1/h⌉₊ := by
  exact (Fintype.card_congr (show Pt h ≃ Fin ⌈1/h⌉₊ from
    ⟨idx,mk,fun _ => rfl,fun _ => rfl⟩)).trans (Fintype.card_fin _)

theorem size (hh : 0 < h) (hu : h ≤ 1) : (Fintype.card (Pt h):ℝ)*h ≤ 2 := by
  rw [count]
  have he := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (one_div_pos.mpr hh).le).le hh.le
  rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at he
  linarith only [he,hu]

noncomputable def origin (hh : 0 < h) : Pt h := ⟨⟨0,Nat.ceil_pos.mpr (one_div_pos.mpr hh)⟩⟩
noncomputable def put (hh : 0 < h) (x : ℝ) : Pt h :=
  if h' : ⌊x/h⌋₊ < ⌈1/h⌉₊ then ⟨⟨⌊x/h⌋₊,h'⟩⟩ else origin hh

theorem put_ok {x' : ℝ} (hh : 0 < h) (hl : 0 ≤ x') (hu : x' < 1) (he : Aligned h x') :
    (put hh x').x = x' := by
  obtain ⟨i,rfl⟩ := he
  have hp : 0 ≤ i := Int.cast_nonneg_iff.mp (nonneg_of_mul_nonneg_left hl hh)
  have h₁ : ((i.toNat:ℕ):ℝ) = i := by rw [← Int.cast_natCast,Int.toNat_of_nonneg hp]
  have hv : i.toNat < ⌈1/h⌉₊ := Nat.lt_ceil.mpr (by rwa [h₁,lt_div_iff₀ hh])
  have hw : ⌊(i:ℝ)*h/h⌋₊ = i.toNat := by rw [mul_div_cancel_right₀ _ hh.ne',←h₁,Nat.floor_natCast]
  rw [x,put,dite_eq_left (hw.symm ▸ hv)]
  simp only [hw,h₁]

end Pt

end
end Sorting.Pooling
