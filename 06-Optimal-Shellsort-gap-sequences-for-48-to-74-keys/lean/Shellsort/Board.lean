module

public import Shellsort.Digits

/-! Pointwise decoding of the nine mixed-radix digits. -/
@[expose] public section
namespace Shellsort.Grid

open Planes Price Rank

def pick (t r : Nat) (f : Nat → Bool) : Nat :=
  orAll ((List.range (radix r)).map (fun j => if f j then column t r j else 0))

def fields (t : Nat) (f : Nat → Nat) : Cells := memo 9 [] fun r =>
  [pick t r (fun j => (f j).testBit 0),pick t r (fun j => (f j).testBit 1)]

def totals (a b : Cells) : Cells :=
  memo 9 [] fun r => addWord (a r) (b ((r+1)%9))

def lo (w : Word) := w[0]?.getD 0
def hi (w : Word) := w[1]?.getD 0

def barrier (a b c : Cells) :=
  cut (orAll (b 3) &&& above (c 2) [unitMask]) (orAll (a 0))

def startPenalty (r : Nat) (y : Word) : Word :=
  [if 4 ≤ r ∧ r ≤ 7 then hi y else 0]

def targetPenalty (x : Word) : Word :=
  [cut (hi x) (lo x),hi x &&& lo x]

theorem any_true (i : Nat) (xs : Word) :
    bit i (orAll xs) = true ↔ ∃ x ∈ xs, bit i x = true := by
  induction xs with
  | nil => simp [orAll]
  | cons x xs ih => simp [orAll,ih]

theorem any_val (i : Nat) (xs : Word) :
    bit i (orAll xs) = true ↔ 0 < val i xs := by
  induction xs with
  | nil => simp [orAll,val]
  | cons x xs ih =>
    rw [orAll,val,bit_or,Bool.or_eq_true,ih]
    cases bit i x <;> simp <;> omega

variable {i : Nat}

theorem pick_read (t r : Nat) (hi' : i < width) (f : Nat → Bool) :
    bit i (pick t r f) = f (digit (width*t+i) r) := by
  apply Bool.eq_iff_iff.mpr
  rw [pick,any_true]
  constructor
  · rintro ⟨x,hx,ht⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    split at ht
    · have he := (column_true _ hi' (List.mem_range.mp hj)).mp ht
      rw [he]
      assumption
    · simp at ht
  · intro h
    refine ⟨column t r (digit (width*t+i) r),List.mem_map.mpr ?_,?_⟩
    · exact ⟨digit (width*t+i) r,List.mem_range.mpr (digit_bound _ _),by simp [h]⟩
    · exact (column_true _ hi' (digit_bound _ _)).mpr rfl

theorem two_bits {u : Nat} (h : u < 4) :
    (u.testBit 0).toNat + 2 * (u.testBit 1).toNat = u := by
  have a : ∀ k : Fin 4, (k.val.testBit 0).toNat + 2 * (k.val.testBit 1).toNat = k.val :=
    by decide +kernel
  exact a ⟨u,h⟩

theorem fields_read (t : Nat) (hi' : i < width) (f : Nat → Nat)
    (hf : ∀ j : Fin 10, f j < 4) :
    Represents i 9 (fields t f) (fun r => f (digit (width*t+i) r)) := by
  intro r hr
  unfold fields
  rw [memo_of_lt hr]
  simp only [val,pick_read t _ hi',Nat.mul_zero,Nat.add_zero]
  exact two_bits (hf ⟨_,digit_small _ _⟩)

theorem X_read (t : Nat) (hi' : i < width) :
    Represents i 9 (fields t fstDigit) (X (width*t+i)) :=
  fields_read _ hi' _ (by decide +kernel)

theorem Y_read (t : Nat) (hi' : i < width) :
    Represents i 9 (fields t sndDigit) (Y (width*t+i)) :=
  fields_read _ hi' _ (by decide +kernel)

theorem V_read (t : Nat) (hi' : i < width) :
    Represents i 9 (totals (fields t fstDigit) (fields t sndDigit)) (V (width*t+i)) := by
  intro r hr
  rw [totals,memo_of_lt hr,val_addWord,X_read _ hi' r hr,Y_read _ hi' _ (Nat.mod_lt _ (by decide))]
  rfl

theorem barrier_true (t : Nat) (hi' : i < width) :
    bit i (barrier (fields t fstDigit) (fields t sndDigit)
      (totals (fields t fstDigit) (fields t sndDigit))) = true ↔ forbidden (width*t+i) := by
  have hm : bit i unitMask = true := bit_mask hi'
  rw [barrier,bit_cut,bit_and,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    ←Bool.not_eq_true,any_val,any_val,above_true,X_read _ hi' 0 (by decide),
    Y_read _ hi' 3 (by decide), V_read _ hi' 2 (by decide), val,hm,val]
  unfold forbidden
  simp only [Bool.toNat_true]
  omega

theorem startPenalty_read (i r : Nat) (y : Word) (hy : val i y < 4) :
    val i (startPenalty r y) = localLoss r (val i y) := by
  unfold startPenalty localLoss
  rw [val,val]
  by_cases h : 4 ≤ r ∧ r ≤ 7
  · rw [ite_eq_left h,hi,val_getD]
    have ht : ∀ a : Fin 4, (a.val.testBit 1).toNat = if 2 ≤ a.val then 1 else 0 :=
      by decide +kernel
    have := ht ⟨_,hy⟩
    simpa [h.1,h.2] using this
  · rw [ite_eq_right h,bit_zero]
    split <;> simp_all <;> omega

theorem targetPenalty_read (i : Nat) (x : Word) (hx : val i x < 4) :
    val i (targetPenalty x) = val i x - 1 := by
  simp only [targetPenalty,val,hi,lo,bit_cut,bit_and,val_getD]
  have ht : ∀ a : Fin 4,
      (a.val.testBit 1 && !a.val.testBit 0).toNat +
      2 * ((a.val.testBit 1 && a.val.testBit 0).toNat + 2 * 0) = a.val - 1 := by decide +kernel
  exact ht ⟨_,hx⟩

theorem X_small (s r : Nat) : X s r < 4 := by
  have ht : ∀ a : Fin 10, fstDigit a < 4 := by decide +kernel
  exact ht ⟨_,digit_small _ _⟩

theorem Y_small (s r : Nat) : Y s r < 4 := by
  have ht : ∀ a : Fin 10, sndDigit a < 4 := by decide +kernel
  exact ht ⟨_,digit_small _ _⟩

end Shellsort.Grid
