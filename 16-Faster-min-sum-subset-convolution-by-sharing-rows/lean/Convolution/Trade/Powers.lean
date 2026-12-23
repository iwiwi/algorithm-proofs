module

public import Convolution.Stream.Semantics

@[expose] public section
set_option autoImplicit false

/-! Rational endpoint for linear precision and near-input peak space.
The integer inequalities include the loss from the one rounded split. -/

namespace MSSC.Trade
set_option exponentiation.threshold 10000

def kept (n : Nat) := 2243*n/3067
def rate (n : Nat) := 280873500^n/100000000^n
def peak (n : Nat) := 257998900^n/100000000^n
def streamRate (n : Nat) := 285889000^n/100000000^n

theorem cube_le_rate (n : Nat) : 2^n ≤ rate n := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem memory_strict : 257998900^2243 < 2^3067 * 100000000^2243 := by decide +kernel

theorem stream_strict :
    (3*100000000)^824 * 280873500^2243 < 285889000^3067 := by decide +kernel

theorem kept_le (n : Nat) : kept n ≤ n :=
  Nat.div_le_of_le_mul (by omega)

theorem kept_space (n : Nat) : peak (kept n) ≤ 2^n := by
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm]
  apply (Nat.pow_le_pow_iff_left (by decide : 3067 ≠ 0)).mp
  have hm : kept n * 3067 ≤ 2243*n := Nat.div_mul_le_self ..
  let r := 2243*n-kept n*3067
  have he : kept n*3067+r=2243*n := Nat.add_sub_of_le hm
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 100000000^r from Nat.pow_pos (by decide))
  calc
    _ ≤ (257998900^(kept n))^3067 * 257998900^r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = (257998900^2243)^n := by rw [← Nat.pow_mul,← Nat.pow_add,he,Nat.pow_mul]
    _ ≤ (2^3067 * 100000000^2243)^n := Nat.pow_le_pow_left (Nat.le_of_lt memory_strict) _
    _ = _ := by
      rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_assoc,← Nat.pow_mul 100000000 (kept n),
        ← Nat.pow_add,he,Nat.pow_mul 100000000,← Nat.pow_mul 2,← Nat.pow_mul 2,Nat.mul_comm 3067]

variable {n m d : Nat}

theorem transfer {A B C : Nat} (h : A^824 * B^2243 ≤ C^3067)
    (p : 0 < B) (h₂ : A ≤ 2*B) (hm : m=kept n) (hd : m+d=n) :
    A^d * B^m ≤ 2*C^n := by
  let r := 2243*n % 3067
  have hr : 3067*m + r = 2243*n := by rw [hm]; exact Nat.div_add_mod _ _
  have hr' : r < 3067 := Nat.mod_lt _ (by decide)
  have he : d*3067 = 824*n+r := by omega
  apply (Nat.pow_le_pow_iff_left (by decide : 3067 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < B^r from Nat.pow_pos p)
  calc
    _ = (A^824 * B^2243)^n * A^r := by
      rw [Nat.mul_pow,Nat.mul_assoc,← Nat.pow_mul B,← Nat.pow_add,Nat.mul_comm m,
        hr,← Nat.pow_mul A,he,Nat.pow_add,Nat.mul_pow,← Nat.pow_mul A,← Nat.pow_mul B]
      ac_rfl
    _ ≤ (C^3067)^n * (2*B)^r :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left h₂ _)
    _ ≤ (C^n)^3067 * (2^3067 * B^r) := by
      rw [← Nat.pow_mul C,← Nat.pow_mul C,Nat.mul_comm 3067,Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (by decide) (Nat.le_of_lt hr')))
    _ = _ := by rw [Nat.mul_pow]; ac_rfl

theorem time_bound (hm : m=kept n) (hd : m+d=n) :
    3^d * (rate m+1) ≤ 4*(streamRate n+1) := by
  have h := transfer (Nat.le_of_lt stream_strict) (by decide) (by decide) hm hd
  have ht : 3^d * 280873500^m * 100000000^n ≤ 2*285889000^n * 100000000^m := by
    rw [← hd,Nat.pow_add] at h ⊢
    rw [Nat.mul_pow] at h
    rw [Nat.pow_add 285889000]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul_right (100000000^m) h) (Nat.le_of_eq (by ac_rfl)))
  have h₁ : 3^d * rate m ≤ 2*(streamRate n+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 100000000^n * 100000000^m from
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    have hl := Nat.le_of_lt (cover_lower (285889000^n) (show 0 < 100000000^n from Nat.pow_pos (by decide)))
    calc
      _ = 3^d * (rate m * 100000000^m) * 100000000^n := by ac_rfl
      _ ≤ 3^d * 280873500^m * 100000000^n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
      _ ≤ _ := ht
      _ ≤ _ := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hl))
        (Nat.le_of_eq (by unfold streamRate; ac_rfl))
  have hl : 1 ≤ rate m := Nat.le_trans (Nat.pow_pos (by decide)) (cube_le_rate m)
  rw [Nat.mul_add,Nat.mul_one]
  have hh := Nat.le_mul_of_pos_right (3^d) hl
  omega

end MSSC.Trade
