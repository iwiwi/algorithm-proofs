module

public import Convolution.Stream.Semantics

@[expose] public section
set_option autoImplicit false

/-! Integer inequalities for the two rates of the recursive wrapper.
All fixed powers are small enough to be checked by kernel reduction. -/

namespace MSSC

theorem memory_strict : 280873497^149 < 2^222 * 100000000^149 := by decide +kernel

theorem stream_strict :
    (3*100000000*1000000)^73 * (280873497*1000000)^149 < (100000000*2870244)^222 := by
  decide +kernel

theorem kept_le (n : Nat) : kept n ≤ n :=
  Nat.div_le_of_le_mul (by omega)

theorem kept_space (n : Nat) : rate (kept n) ≤ 2^n := by
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm]
  apply (Nat.pow_le_pow_iff_left (by decide : 222 ≠ 0)).mp
  have hm : kept n * 222 ≤ 149*n := Nat.div_mul_le_self ..
  let r := 149*n-kept n*222
  have he : kept n*222+r=149*n := Nat.add_sub_of_le hm
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 100000000^r from Nat.pow_pos (by decide))
  calc
    _ ≤ (280873497^(kept n))^222 * 280873497^r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = (280873497^149)^n := by rw [← Nat.pow_mul,← Nat.pow_add,he,Nat.pow_mul]
    _ ≤ (2^222 * 100000000^149)^n := Nat.pow_le_pow_left (Nat.le_of_lt memory_strict) _
    _ = _ := by
      rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_assoc,← Nat.pow_mul 100000000 (kept n),
        ← Nat.pow_add,he,Nat.pow_mul 100000000,← Nat.pow_mul 2,← Nat.pow_mul 2,Nat.mul_comm 222]

namespace Halves

variable {n m d : Nat}

theorem transfer {A B C : Nat} (h : A^73 * B^149 ≤ C^222)
    (p : 0 < B) (h₂ : A ≤ 2*B) (hm : m=kept n) (hd : m+d=n) :
    A^d * B^m ≤ 2*C^n := by
  let r := 149*n % 222
  have hr : 222*m + r = 149*n := by rw [hm]; exact Nat.div_add_mod _ _
  have hr' : r < 222 := Nat.mod_lt _ (by decide)
  have he : d*222 = 73*n+r := by omega
  apply (Nat.pow_le_pow_iff_left (by decide : 222 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < B^r from Nat.pow_pos p)
  calc
    _ = (A^73 * B^149)^n * A^r := by
      rw [Nat.mul_pow,Nat.mul_assoc,← Nat.pow_mul B,← Nat.pow_add,Nat.mul_comm m,
        hr,← Nat.pow_mul A,he,Nat.pow_add,Nat.mul_pow,← Nat.pow_mul A,← Nat.pow_mul B]
      ac_rfl
    _ ≤ (C^222)^n * (2*B)^r :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left h₂ _)
    _ ≤ (C^n)^222 * (2^222 * B^r) := by
      rw [← Nat.pow_mul C,← Nat.pow_mul C,Nat.mul_comm 222,Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (by decide) (Nat.le_of_lt hr')))
    _ = _ := by rw [Nat.mul_pow]; ac_rfl

theorem time_bound (hm : m=kept n) (hd : m+d=n) :
    3^d * (rate m+1) ≤ 4*(streamRate n+1) := by
  have h := transfer (Nat.le_of_lt stream_strict) (by decide) (by decide) hm hd
  have ht : 3^d * 280873497^m * 1000000^n ≤ 2*2870244^n * 100000000^m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 100000000^d from Nat.pow_pos (by decide))
    simp only [Nat.mul_pow] at h
    rw [← hd,Nat.pow_add,Nat.pow_add] at h ⊢
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))
  have h₁ : 3^d * rate m ≤ 2*(streamRate n+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 1000000^n * 100000000^m from
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    have hl := Nat.le_of_lt (cover_lower (2870244^n) (show 0 < 1000000^n from Nat.pow_pos (by decide)))
    calc
      _ = 3^d * (rate m * 100000000^m) * 1000000^n := by ac_rfl
      _ ≤ 3^d * 280873497^m * 1000000^n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
      _ ≤ _ := ht
      _ ≤ _ := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hl))
        (Nat.le_of_eq (by unfold streamRate; ac_rfl))
  have hl : 1 ≤ rate m := Nat.le_trans (Nat.pow_pos (by decide)) (cube_le_rate m)
  rw [Nat.mul_add,Nat.mul_one]
  have hh := Nat.le_mul_of_pos_right (3^d) hl
  omega

end Halves
end MSSC
