module

public import Init

/-!
# Parallel arithmetic on columns of bits

One natural number stores a column, one bit per independent instance.
A word is a list of columns, least significant first. All correctness lemmas
are pointwise, with no limit on the number of instances in a batch.
-/

@[expose] public section
namespace Shellsort.Planes

abbrev Word := List Nat

def bit (i x : Nat) : Bool := x.testBit i

def val (i : Nat) : Word → Nat
  | [] => 0
  | x :: xs => (bit i x).toNat + 2 * val i xs

def pop (i : Nat) : Word → Nat
  | [] => 0
  | x :: xs => (bit i x).toNat + pop i xs

def mux (d x y : Nat) : Nat := ((x ^^^ y) &&& d) ^^^ y

def cut (x y : Nat) : Nat := x ^^^ (x &&& y)

variable {i : Nat}

@[simp] theorem bit_zero (i : Nat) : bit i 0 = false := by simp [bit]

@[simp] theorem bit_and (i x y : Nat) : bit i (x &&& y) = (bit i x && bit i y) :=
  Nat.testBit_and _ _ _

@[simp] theorem bit_or (i x y : Nat) : bit i (x ||| y) = (bit i x || bit i y) :=
  Nat.testBit_or _ _ _

@[simp] theorem bit_xor (i x y : Nat) : bit i (x ^^^ y) = (bit i x ^^ bit i y) :=
  Nat.testBit_xor _ _ _

@[simp] theorem bit_mux (i d x y : Nat) :
    bit i (mux d x y) = if bit i d then bit i x else bit i y := by
  simp only [mux, bit_and, bit_xor]
  cases bit i x <;> cases bit i y <;> cases bit i d <;> rfl

@[simp] theorem bit_cut (i x y : Nat) : bit i (cut x y) = (bit i x && !bit i y) := by
  simp only [cut,bit_xor,bit_and]
  cases bit i x <;> cases bit i y <;> rfl

@[simp] theorem bit_mask {i w : Nat} (hw : i < w) : bit i (2^w - 1) = true := by
  simp [bit,Nat.testBit_two_pow_sub_one,hw]

@[simp] theorem pop_append (i : Nat) (xs ys : Word) :
    pop i (xs ++ ys) = pop i xs + pop i ys := by
  induction xs <;> simp_all [pop,Nat.add_assoc]

@[simp] theorem pop_replicate (i k x : Nat) :
    pop i (List.replicate k x) = if bit i x then k else 0 := by
  induction k with
  | zero => simp [pop]
  | succ k ih =>
    rw [List.replicate_succ,pop,ih]
    cases bit i x <;> simp [Nat.add_comm]

@[simp] theorem pop_mask (i d : Nat) (xs : Word) :
    pop i (xs.map (fun a => a &&& d)) = if bit i d then pop i xs else 0 := by
  induction xs with
  | nil => simp [pop]
  | cons x xs ih =>
    rw [List.map_cons,pop,ih]
    cases hd : bit i d <;> simp [hd,pop]

theorem val_lt (i : Nat) (x : Word) : val i x < 2^x.length := by
  induction x with
  | nil => simp [val]
  | cons a x ih =>
    rw [List.length_cons, Nat.pow_succ,val]
    cases bit i a <;> simp <;> omega

/-- Shift all lanes down by one and subtract one in each lane. -/
def nextTop : Word → Nat → Word
  | [], _ => []
  | a :: xs, b =>
    let y := a >>> 1
    (y ^^^ b) :: nextTop xs (cut b y)

theorem nextTop_length (xs : Word) (b : Nat) :
    (nextTop xs b).length = xs.length := by
  induction xs generalizing b <;> simp_all [nextTop]

theorem nextTop_val (i : Nat) (xs : Word) (b : Nat) :
    val i (nextTop xs b) + (bit i b).toNat =
      val (i+1) xs + if bit i b && decide (val (i+1) xs = 0) then 2^xs.length else 0 := by
  induction xs generalizing b with
  | nil => cases bit i b <;> simp [nextTop,val]
  | cons a xs ih =>
    have hsh : bit i (a >>> 1) = bit (i+1) a := by
      simp [bit,Nat.testBit_shiftRight,Nat.add_comm]
    have h := ih (cut b (a >>> 1))
    rw [bit_cut,hsh] at h
    rw [nextTop,val,bit_xor,hsh,val,List.length_cons,Nat.pow_succ]
    cases hb : bit i b <;> cases ha : bit (i+1) a <;>
      by_cases ht : val (i+1) xs = 0 <;>
      simp [hb,ha,ht] at h ⊢ <;> (first | omega | (split <;> omega))

/-- Compare words from low bit to high, retaining the answer at
the highest differing column. Use the input flag in case of equality. -/
def gt : Word → Word → Nat → Nat
  | x::xs, y::ys, d => gt xs ys (mux (x ^^^ y) x d)
  | _, _, d => d

theorem gt_true (i d : Nat) (xs ys : Word) (h : xs.length = ys.length) :
    bit i (gt xs ys d) = true ↔
      val i ys < val i xs ∨ (val i xs = val i ys ∧ bit i d = true) := by
  induction xs generalizing ys d with
  | nil =>
    cases ys <;> simp_all [gt,val]
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [gt, ih _ _ h,bit_mux,bit_xor,val,val]
      cases bit i a <;> cases bit i b <;> cases bit i d <;> simp <;> omega

/-- Produce the low column of a population count and a list of carries.
One full adder for each pair of input columns. -/
def half : Word → Nat × Word
  | [] => (0,[])
  | [a] => (a,[])
  | a::b::xs =>
    let p := half xs
    let u := a ^^^ b
    (u ^^^ p.1, ((a &&& b) ||| (u &&& p.1)) :: p.2)

theorem half_eq (i : Nat) (xs : Word) :
    pop i xs = (bit i (half xs).1).toNat + 2 * pop i (half xs).2 := by
  induction xs using half.induct with
  | case1 => simp [half,pop]
  | case2 a => simp [half,pop]
  | case3 a b xs ih =>
    rw [pop,pop,ih]
    simp only [half,pop,bit_xor,bit_or,bit_and]
    cases bit i a <;> cases bit i b <;> cases bit i (half xs).1 <;> simp <;> omega

def tally : Nat → Word → Word
  | 0, _ => []
  | k+1, xs => (half xs).1 :: tally k (half xs).2

@[simp] theorem tally_length (k : Nat) (xs : Word) : (tally k xs).length = k := by
  induction k generalizing xs <;> simp_all [tally]

theorem tally_le (k i : Nat) (xs : Word) : val i (tally k xs) ≤ pop i xs := by
  induction k generalizing xs with
  | zero => simp [tally,val]
  | succ k ih =>
    rw [tally,val,half_eq i xs]
    have := ih (half xs).2
    omega

def constant : Nat → Nat → Nat → Word
  | 0, _, _ => []
  | k+1, d, x => (if x % 2 = 1 then d else 0) :: constant k d (x/2)

@[simp] theorem const_length (k d x : Nat) :
    (constant k d x).length = k := by
  induction k generalizing x <;> simp_all [constant]

theorem const_val (k d x : Nat) (hd : bit i d = true) (hx : x < 2^k) :
    val i (constant k d x) = x := by
  induction k generalizing x with
  | zero => simp [constant,val]; omega
  | succ k ih =>
    rw [Nat.pow_succ] at hx
    rw [constant,val,ih (x/2) (by omega)]
    split <;> simp [hd] <;> omega

end Shellsort.Planes
