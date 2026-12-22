module

public import RangeMode.Peel

@[expose] public section

/-! A contiguous representation of the pruned product index. The row
and column factors r,c are the sizes at depth t; the top sizes are
r R^t and c S^t. An array of size n means words [0,n); the query is
proved valid for every extension of these words to a total memory.
Each split has two uniform strides and no pointer per entry. -/
namespace RangeMode.Thin
open Rule Digits

abbrev Mem := Nat → Int

def rows (m r t : Nat) := r * (rowSize m)^t
def cols (m c t : Nat) := c * (colSize m)^t

theorem rows_step (m r t : Nat) : rows m r (t+1) = rows m r t * rowSize m := by
  rw [rows,rows,Nat.pow_succ,Nat.mul_assoc]
theorem cols_step (m c t : Nat) : cols m c (t+1) = cols m c t * colSize m := by
  rw [cols,cols,Nat.pow_succ,Nat.mul_assoc]

theorem rows_zero (m r : Nat) : rows m r 0 = r := by simp [rows]
theorem cols_zero (m c : Nat) : cols m c 0 = c := by simp [cols]

/-- At zero budget store the full remaining product. At zero depth
    with budget left store only the two factors. -/
def slots (m r c : Nat) : Nat → Nat → Nat
  | t, 0 => rows m r t * cols m c t
  | 0, _+1 => r+c
  | t+1, s+1 => privateCount m * slots m r c t (s+1) + common m * slots m r c t s

/-- A single fixed-size record of width w is read as one memory view. -/
def view (mem : Mem) (start : Nat) : Mem := fun i => mem (start+i)

def Agrees (n : Nat) (a b : Mem) := ∀ i, i < n → a i = b i

/-- Fixed-stride concatenation into a dense array. -/
def pack (w : Nat) (blocks : Nat → Mem) : Mem :=
  fun i => blocks (i/w) (i%w)

def append (n : Nat) (a b : Mem) : Mem :=
  fun i => if i < n then a i else b (i-n)

theorem pack_at {w n i : Nat} {mem : Mem} {blocks : Nat → Mem}
    (h : Agrees (n*w) mem (pack w blocks)) (hi : i < n) :
    Agrees w (view mem (i*w)) (blocks i) := by
  intro j hj
  have hp := h _ (pair_lt hi hj)
  rw [pack, pair_fst hj, pair_snd hj] at hp
  exact hp

theorem left_part {n m : Nat} {mem a b : Mem} (h : Agrees (n+m) mem (append n a b)) :
    Agrees n mem a := by
  intro i hi
  rw [h i (by omega), append, ite_eq_left hi]

theorem right_part {n m : Nat} {mem a b : Mem} (h : Agrees (n+m) mem (append n a b)) :
    Agrees m (view mem n) b := by
  intro i hi
  rw [view, h (n+i) (by omega), append, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Compiler specification. Evaluate each shared or private child
    matrix once, then recurse on it. No input rows need to be retained
    unless represented by the scalar leaves. -/
def build (m r c : Nat) : Nat → Nat → Matrix → Matrix → Mem
  | t, 0, X, Y => pack (cols m c t) (entry (2^t) X Y)
  | 0, _+1, X, Y => append r (fun i => X i 0) (fun j => Y j 0)
  | t+1, s+1, X, Y =>
    append (privateCount m * slots m r c t (s+1))
      (pack (slots m r c t (s+1)) (fun id =>
        build m r c t (s+1) (PL m X id) (PR m Y id)))
      (pack (slots m r c t s) (fun id =>
        build m r c t s (SL m X id) (SR m Y id)))

def leaves : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 1
  | t+1, s+1 => leaves t (s+1) + 6 * leaves t s

/-- Each recursive call consumes six shared answers and one private
    answer. The record bounds the scalar operations of split and combine.
    `slots` and the dimension strides are read from a small header. -/
def combine (ownVal : Work Int) (f : Nat → Nat → Work Int) : Work Int :=
  ⟨six (fun a b => (f a b).val) - ownVal.val,
   600 + ownVal.time + (f 0 0).time + (f 0 1).time + (f 0 2).time +
     (f 1 0).time + (f 1 1).time + (f 1 2).time⟩

def query (m r c : Nat) : Nat → Nat → Mem → Nat → Nat → Work Int
  | t, 0, mem, i, j => ⟨mem (pair (cols m c t) i j), 10⟩
  | 0, _+1, mem, i, j => ⟨mem i * mem (r+j), 10⟩
  | t+1, s+1, mem, i, j =>
    let i' := i / rowSize m
    let j' := j / colSize m
    let wp := slots m r c t (s+1)
    let ws := slots m r c t s
    let tail := view mem (privateCount m * wp)
    combine
      (query m r c t (s+1) (view mem (own m i j * wp)) i' j')
      (fun a b => query m r c t s (view tail (shared m i j a b * ws)) i' j')

theorem query_time (m r c t s : Nat) (mem : Mem) (i j : Nat) :
    (query m r c t s mem i j).time + 100 ≤ 110 * leaves t s := by
  induction t generalizing s mem i j with
  | zero => cases s <;> simp [query, leaves]
  | succ t ih =>
    cases s with
    | zero => simp [query, leaves]
    | succ s =>
      let i' := i / rowSize m
      let j' := j / colSize m
      let wp := slots m r c t (s+1)
      let ws := slots m r c t s
      let tail := view mem (privateCount m * wp)
      have hp := ih (s+1) (view mem (own m i j * wp)) i' j'
      have hs := fun a b => ih s (view tail (shared m i j a b * ws)) i' j'
      have h00 := hs 0 0
      have h01 := hs 0 1
      have h02 := hs 0 2
      have h10 := hs 1 0
      have h11 := hs 1 1
      have h12 := hs 1 2
      dsimp only [wp, tail, ws, i', j'] at hp h00 h01 h02 h10 h11 h12
      simp only [query, combine, leaves]
      omega

theorem query_eq {m r c t s : Nat} {mem : Mem} {X Y : Matrix} {i j : Nat}
    (h : Agrees (slots m r c t s) mem (build m r c t s X Y))
    (hi : i < rows m r t) (hj : j < cols m c t) :
    (query m r c t s mem i j).val = entry (2^t) X Y i j := by
  induction t generalizing s mem X Y i j with
  | zero =>
    cases s with
    | zero =>
      rw [slots, build] at h
      have hp := h _ (pair_lt hi hj)
      rw [pack, pair_fst hj, pair_snd hj] at hp
      exact hp
    | succ s =>
      rw [slots,build] at h
      rw [rows_zero] at hi
      rw [cols_zero] at hj
      have hu := left_part h i hi
      have hv := right_part h j hj
      change mem (r+j) = Y j 0 at hv
      simp only [query, hu, hv, entry, dot, sumI, Int.zero_add]
  | succ t ih =>
    cases s with
    | zero =>
      rw [slots,build] at h
      have hp := h _ (pair_lt hi hj)
      rw [pack, pair_fst hj, pair_snd hj] at hp
      exact hp
    | succ s =>
      rw [slots,build] at h
      rw [rows_step] at hi
      rw [cols_step] at hj
      have hi' := (Nat.div_lt_iff_lt_mul (row_pos m)).mpr hi
      have hj' := (Nat.div_lt_iff_lt_mul (col_pos m)).mpr hj
      have hp := ih (pack_at (left_part h) (own_lt m i j)) hi' hj'
      have hs := fun a ha b hb =>
        ih (pack_at (right_part h) (shared_lt m i j (a := a) (b := b) ha hb)) hi' hj'
      have he := decode m (2^t) X Y i j
      dsimp only at he
      rw [Nat.pow_succ, Nat.mul_comm (2^t), ← he]
      simp only [query, combine, hp]
      apply congrArg (fun z => z - entry (2^t) (PL m X (own m i j)) (PR m Y (own m i j))
        (i / rowSize m) (j / colSize m))
      apply six_congr
      exact hs

end RangeMode.Thin
