module

public import Shellsort.Price

/-!
# Encoding a vector of nine start and target counts

The local choices are the rows of a triangle in increasing (x,y) order.
The last local choice is absent in groups 4 through 7. We split the
mixed-radix number after six of its nine digits.
-/

@[expose] public section
namespace Shellsort.Grid

open Planes Price Rank

abbrev width := 810000
abbrev tiles := 486
abbrev size := 393660000

def radix (r : Nat) : Nat := if r < 4 then 10 else if r < 8 then 9 else 6

def strideAt : Nat → Nat
  | 0 => 1
  | 1 => 10
  | 2 => 100
  | 3 => 1000
  | 4 => 10000
  | 5 => 90000
  | 6 => 810000
  | 7 => 7290000
  | _ => 65610000

def period (r : Nat) := strideAt r * radix r

def depth : Nat → Nat
  | 0 => 17
  | 1 => 14
  | 2 => 10
  | 3 => 7
  | 4 => 4
  | _ => 0

def digit (s r : Nat) :=
  if r < 6 then (s % width % period r) / strideAt r
  else s / width / (strideAt r / width) % radix r

def fstDigit (j : Nat) := if j < 1 then 0 else if j < 3 then 1 else if j < 6 then 2 else 3
def sndDigit (j : Nat) := j - fstDigit j * (fstDigit j + 1) / 2

def X (s : Nat) : Counts := fun r => fstDigit (digit s r)
def Y (s : Nat) : Counts := fun r => sndDigit (digit s r)
def V (s : Nat) : Counts := fun r => X s r + Y s ((r+1)%9)

def forbidden (s : Nat) : Prop := X s 0 = 0 ∧ 0 < Y s 3 ∧ 2 ≤ V s 2

def localLoss (r y : Nat) : Nat :=
  if 4 ≤ r ∧ r ≤ 7 ∧ 2 ≤ y then 1 else 0

def unitMask := 2^width - 1

theorem stride_pos (r : Nat) : 0 < strideAt r := by
  unfold strideAt
  split <;> decide

theorem radix_pos (r : Nat) : 0 < radix r := by
  unfold radix
  split <;> first | decide | (split <;> decide)

theorem digit_bound (s r : Nat) : digit s r < radix r := by
  unfold digit
  split
  · rw [Nat.div_lt_iff_lt_mul (stride_pos r),Nat.mul_comm]
    exact Nat.mod_lt _ (Nat.mul_pos (stride_pos r) (radix_pos r))
  · exact Nat.mod_lt _ (radix_pos r)

theorem digit_small (s r : Nat) : digit s r < 10 := by
  have := digit_bound s r
  unfold radix at this
  split at this
  · exact this
  · split at this <;> omega

theorem fits_V (s : Nat) : Fits 9 (V s) := by
  have table : ∀ r : Fin 9, ∀ u v : Fin 10, u.val < radix r.val →
      v.val < radix ((r.val+1)%9) →
      fstDigit u + sndDigit v ≤ (48+(9-1)-r.val)/9 := by decide +kernel
  intro r hr
  rw [pos_len]
  exact table ⟨r,hr⟩ ⟨_,digit_small s r⟩ ⟨_,digit_small s ((r+1)%9)⟩
    (digit_bound s r) (digit_bound s ((r+1)%9))

theorem width_ok {r : Nat} (hr : r < 6) : width ≤ period r * 2^(depth r) := by
  have all : ∀ q : Fin 6, width ≤ period q * 2^(depth q) := by decide +kernel
  exact all ⟨r,hr⟩

theorem index_div {i : Nat} (hi : i < width) (t : Nat) : (width*t+i) / width = t := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hi,Nat.zero_add]

theorem index_mod {i : Nat} (hi : i < width) (t : Nat) : (width*t+i) % width = i := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

/-- Concatenate 2^k copies of the low p columns, assuming the high bits
of a are zero. This constructs the periodic masks from short patterns. -/
def repeatBits (p a : Nat) : Nat → Nat
  | 0 => a
  | k+1 =>
    let z := repeatBits p a k
    z ||| (z <<< (p*2^k))

theorem repeatBits_read (i p a k : Nat) (hz : ∀ j, p ≤ j → bit j a = false) :
    bit i (repeatBits p a k) =
      (decide (i < p*2^k) && bit (i%p) a) := by
  induction k generalizing i with
  | zero =>
    by_cases hi : i < p
    · simp [repeatBits,hi,Nat.mod_eq_of_lt hi]
    · simp [repeatBits,hz i (by omega),hi]
  | succ k ih =>
    have hm : bit i (repeatBits p a k <<< (p*2^k)) =
        (decide (i ≥ p*2^k) && bit (i-p*2^k) (repeatBits p a k)) :=
      Nat.testBit_shiftLeft _
    rw [repeatBits,bit_or,hm,ih,ih,Nat.pow_succ,←Nat.mul_assoc]
    by_cases hi : i < p*2^k
    · simp [hi,show ¬ i ≥ p*2^k by omega,show i < p*2^k*2 by omega]
    · have hmod : (i-p*2^k)%p = i%p := by
        calc
          _ = ((i-p*2^k)+p*2^k)%p := (Nat.add_mul_mod_self_left _ _ _).symm
          _ = _ := by rw [Nat.sub_add_cancel (by omega)]
      rw [hmod]
      have hlt : i - p*2^k < p*2^k ↔ i < p*2^k*2 := by omega
      simp [hi,show i ≥ p*2^k by omega,hlt]

def strip (b j : Nat) := (2^b - 1) <<< (b*j)

theorem strip_true (i b j : Nat) (hb : 0 < b) :
    bit i (strip b j) = true ↔ i / b = j := by
  simp only [strip,bit,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_iff]
  rw [Nat.eq_iff_le_and_ge,Nat.div_le_iff_le_mul hb,Nat.le_div_iff_mul_le hb,Nat.mul_comm j b]
  omega

def column (t r j : Nat) : Nat :=
  if r < 6 then repeatBits (period r) (strip (strideAt r) j) (depth r)
  else if t / (strideAt r / width) % radix r = j then unitMask else 0

theorem column_true {i r j : Nat} (t : Nat) (hi : i < width) (hj : j < radix r) :
    bit i (column t r j) = true ↔ digit (width*t+i) r = j := by
  have hz (x : Nat) (hx : period r ≤ x) : bit x (strip (strideAt r) j) = false := by
    rw [←Bool.not_eq_true,strip_true _ _ _ (stride_pos _)]
    intro he
    have hlt : x / strideAt r < radix r := he.symm ▸ hj
    rw [Nat.div_lt_iff_lt_mul (stride_pos r),Nat.mul_comm] at hlt
    exact Nat.not_lt.mpr hx hlt
  by_cases hr : r < 6
  · simp only [column,hr,↓reduceIte,digit,index_mod hi]
    rw [repeatBits_read _ _ _ _ hz]
    have hc := Nat.lt_of_lt_of_le hi (width_ok hr)
    simp only [hc,decide_true,Bool.true_and]
    exact strip_true _ _ _ (stride_pos _)
  · simp only [column,hr,↓reduceIte,digit,index_div hi]
    split <;> simp_all [unitMask]

end Shellsort.Grid
