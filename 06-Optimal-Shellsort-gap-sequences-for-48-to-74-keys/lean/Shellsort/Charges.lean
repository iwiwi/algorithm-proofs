module

public import Shellsort.Pass

/-!
# Later charges in increasing rank order

A marker indicates membership among the keys read so far, including
the key currently being charged. The marked positions of a sorted
chain form an initial segment.
-/

@[expose] public section
namespace Shellsort.Rank

abbrev Mark := Nat → Bool
abbrev Counts := Nat → Nat

def mass (M : Mark) (ps : List Nat) := (ps.filter M).length

theorem mass_le (M : Mark) (ps : List Nat) : mass M ps ≤ ps.length :=
  List.length_filter_le _ _

def counts (h : Nat) (M : Mark) : Counts :=
  fun r => mass M (positions 48 h r)

def packed (h : Nat) (c : Counts) : Mark :=
  fun p => decide (p / h < c (p % h))

def tip (h : Nat) (c : Counts) (r : Nat) := r + h * (c r - 1)

def loss (h : Nat) (M : Mark) (p : Nat) :=
  mass M (positions p h (p % h)) - 1

def fee (h : Nat) (M : Mark) (p : Nat) := p / h - loss h M p

def later (c : Counts) (r : Nat) :=
  let m₉ := packed 9 c
  let b := counts 7 m₉
  let m₇ := packed 7 b
  let a := counts 4 m₇
  let m₄ := packed 4 a
  let p := tip 9 c r
  let q := tip 7 b (p%7)
  let s := tip 4 a (q%4)
  fee 7 m₉ p + (fee 4 m₇ q + fee 1 m₄ s)

variable {h r p i n : Nat} {c : Counts}

@[simp] theorem pos_len (n h r : Nat) :
    (positions n h r).length = (n+(h-1)-r)/h := by simp [positions]

theorem pos_len_le (n r : Nat) (hp : 0 < h) : (positions n h r).length ≤ n := by
  apply Classical.byContradiction
  intro h0
  have ht : n < (n+(h-1)-r)/h := by simpa using Nat.lt_of_not_ge h0
  rw [positions_lt hp] at ht
  have := Nat.le_mul_of_pos_left n hp
  omega

theorem earlier_length (p : Nat) (hp : 0 < h) :
    (positions p h (p % h)).length = p/h := by
  have ht (i : Nat) : i < (positions p h (p % h)).length ↔ i < p/h := by
    rw [pos_len,positions_lt hp]
    conv => lhs; rhs; rw [← Nat.mod_add_div p h]
    rw [Nat.add_lt_add_iff_left, Nat.mul_lt_mul_left hp]
  have h₁ := ht (p/h)
  have h₂ := ht (positions p h (p % h)).length
  omega

def Fits (h : Nat) (c : Counts) : Prop :=
  ∀ r < h, c r ≤ (positions 48 h r).length

theorem fits_counts (h : Nat) (M : Mark) : Fits h (counts h M) :=
  fun _ _ => mass_le _ _

theorem tip_lt (hc : Fits h c) (hp : 0 < h) (hn : h ≤ 48) (hr : r < h) :
    tip h c r < 48 := by
  have hb := hc r hr
  rw [pos_len] at hb
  by_cases hz : c r = 0
  · simp [tip,hz]; omega
  · exact (positions_lt hp).mp (show c r - 1 < _ by omega)

end Shellsort.Rank
