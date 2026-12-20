module

public import Shellsort.Planes

/-! Unsigned parallel arithmetic for the upper bound. -/

@[expose] public section
namespace Shellsort.Planes

variable {i : Nat}

theorem tally_eq (i k : Nat) (xs : Word) (h : pop i xs < 2^k) :
    val i (tally k xs) = pop i xs := by
  induction k generalizing xs with
  | zero => simp [tally,val]; omega
  | succ k ih =>
    rw [Nat.pow_succ,half_eq] at h
    rw [tally,val,ih _ (by omega),half_eq i xs]

def orAll : Word → Nat
  | [] => 0
  | x::xs => x ||| orAll xs

theorem orAll_false (i : Nat) (xs : Word) :
    bit i (orAll xs) = false ↔ pop i xs = 0 := by
  induction xs with
  | nil => simp [orAll,pop]
  | cons a xs ih => simp [orAll,pop,ih]

theorem bit_bound (i a : Nat) : (bit i a).toNat ≤ 1 := by
  cases bit i a <;> decide

theorem pop_le (i : Nat) (xs : Word) : pop i xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [pop,List.length_cons]
    have := bit_bound i x
    omega

theorem val_getD (i : Nat) (xs : Word) (j : Nat) :
    bit i (xs[j]?.getD 0) = (val i xs).testBit j := by
  induction xs generalizing j with
  | nil => simp [val]
  | cons a xs ih =>
    cases j with
    | zero => rw [val,Nat.testBit_zero]; simp; cases bit i a <;> simp
    | succ j =>
      have he : val i (a::xs) / 2 = val i xs := by
        rw [val]
        have := bit_bound i a
        omega
      rw [Nat.testBit_succ, he, ← ih]
      rfl

def muxWord (d : Nat) (xs ys : Word) : Word := xs.zipWith (mux d) ys

theorem muxWord_length (d : Nat) (xs ys : Word) :
    (muxWord d xs ys).length = min xs.length ys.length := List.length_zipWith

theorem val_muxWord (i d : Nat) (x y : Word) (h : x.length = y.length) :
    val i (muxWord d x y) = if bit i d then val i x else val i y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [muxWord]
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      change val i (mux d a b :: muxWord d x y) = _
      rw [val,ih _ (Nat.succ.inj h),bit_mux]
      cases bit i d <;> rfl

def propagate : Word → Nat → Word
  | [], c => [c]
  | a::xs, c => (a ^^^ c) :: propagate xs (a &&& c)

theorem propagate_length (xs : Word) (c : Nat) :
    (propagate xs c).length = xs.length + 1 := by
  induction xs generalizing c <;> simp_all [propagate]

theorem val_propagate (i : Nat) (xs : Word) (c : Nat) :
    val i (propagate xs c) = val i xs + (bit i c).toNat := by
  induction xs generalizing c with
  | nil => simp [propagate,val]
  | cons a xs ih =>
    simp only [propagate,val,ih,bit_and,bit_xor]
    cases bit i a <;> cases bit i c <;> simp <;> omega

def ripple : Word → Word → Nat → Word
  | [], ys, c => propagate ys c
  | a::xs, [], c => propagate (a::xs) c
  | a::xs, b::ys, c =>
    let q := a ^^^ b
    (q ^^^ c) :: ripple xs ys ((a &&& b) ||| (q &&& c))

theorem ripple_length (xs ys : Word) (c : Nat) :
    (ripple xs ys c).length = max xs.length ys.length + 1 := by
  induction xs generalizing ys c with
  | nil => simp [ripple,propagate_length]
  | cons a xs ih =>
    cases ys <;> simp [ripple,ih,propagate_length] <;> omega

theorem val_ripple (i : Nat) (xs ys : Word) (c : Nat) :
    val i (ripple xs ys c) = val i xs + val i ys + (bit i c).toNat := by
  induction xs generalizing ys c with
  | nil => simp [ripple,val_propagate,val]
  | cons a xs ih =>
    cases ys with
    | nil => simp [ripple,val_propagate,val]
    | cons b ys =>
      simp only [ripple,val,ih,bit_and,bit_or,bit_xor]
      cases bit i a <;> cases bit i b <;> cases bit i c <;> simp <;> omega

def addWord (x y : Word) : Word := ripple x y 0

@[simp] theorem val_addWord (i : Nat) (x y : Word) :
    val i (addWord x y) = val i x + val i y := by simp [addWord,val_ripple]

@[simp] theorem addWord_length (x y : Word) :
    (addWord x y).length = max x.length y.length + 1 := ripple_length _ _ _

def pad (n : Nat) (xs : Word) : Word := xs ++ List.replicate n 0

@[simp] theorem pad_length (n : Nat) (xs : Word) : (pad n xs).length = xs.length+n := by
  simp [pad]

@[simp] theorem val_pad (i n : Nat) (xs : Word) : val i (pad n xs) = val i xs := by
  induction xs with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih =>
      simp [pad,List.replicate_succ,val] at ih ⊢
      omega
  | cons x xs ih => simp only [pad,List.cons_append,val] at ih ⊢; rw [ih]

def above (x y : Word) : Nat :=
  gt (pad (y.length - x.length) x) (pad (x.length - y.length) y) 0

theorem above_true (i : Nat) (xs ys : Word) :
    bit i (above xs ys) = true ↔ val i ys < val i xs := by
  unfold above
  rw [gt_true i _ _ _ (by simp only [pad_length]; omega)]
  simp

theorem above_false (i : Nat) (xs ys : Word) :
    bit i (above xs ys) = false ↔ val i xs ≤ val i ys := by
  rw [←Bool.not_eq_true,above_true]
  omega

end Shellsort.Planes

