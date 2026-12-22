module

public import RangeMode.Combine

@[expose] public section

/-! Sorted ranks, one-sided rounding, and an explicit enumeration of the
possible errors. The left table is a permutation of N boundaries. For a
given right boundary the true predicate is an initial segment in this
permutation, and only the last partial bucket can be missed. -/
namespace RangeMode.Bucket

abbrev Weights := Nat → Int

def order (N : Nat) (x : Weights) : List Nat :=
  (List.range N).mergeSort (fun i j => decide (x i ≤ x j))

def rank (xs : List Nat) (i : Nat) := xs.findIdx (· == i)

def cut (xs : List Nat) (x : Weights) (y : Int) := xs.findIdx (fun i => decide (y < x i))

theorem order_len (N : Nat) (x : Weights) : (order N x).length = N := by
  simp [order]

theorem rank_spec {xs : List Nat} {i : Nat} (hi : i ∈ xs) :
    rank xs i < xs.length ∧ xs[rank xs i]? = some i := by
  unfold rank
  have hh : xs.findIdx (· == i) < xs.length :=
    List.findIdx_lt_length_of_exists ⟨i, hi, by simp⟩
  refine ⟨hh, ?_⟩
  rw [List.getElem?_eq_getElem hh]
  exact congrArg some (eq_of_beq (List.findIdx_getElem (w := hh)))

theorem order_sorted (N : Nat) (x : Weights) :
    (order N x).Pairwise (fun i j => x i ≤ x j) := by
  have trans : ∀ a b c, decide (x a ≤ x b) → decide (x b ≤ x c) → decide (x a ≤ x c) := by
    simp only [decide_eq_true_eq]
    intro a b c ab bc
    omega
  have total : ∀ a b, decide (x a ≤ x b) || decide (x b ≤ x a) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    intro a b
    omega
  simpa [order] using List.pairwise_mergeSort
    (le := fun a b => decide (x a ≤ x b)) trans total (List.range N)

theorem cut_spec {xs : List Nat} {x : Weights} {i : Nat} (hi : i ∈ xs)
    (hs : xs.Pairwise (fun a b => x a ≤ x b)) (y : Int) :
    rank xs i < cut xs x y ↔ x i ≤ y := by
  have h := rank_spec hi
  have he := h.2
  rw [List.getElem?_eq_getElem h.1] at he
  have eq := Option.some.inj he
  constructor
  · intro hlt
    have ht := List.not_of_lt_findIdx (p := fun a => decide (y < x a)) hlt
    rw [eq] at ht
    simpa using ht
  · intro hw
    by_cases hlt : rank xs i < cut xs x y
    · exact hlt
    have hc : cut xs x y < xs.length := by omega
    have ht : y < x xs[cut xs x y] := of_decide_eq_true (List.findIdx_getElem
      (p := fun a => decide (y < x a)) (w := hc))
    have hv : x xs[cut xs x y] ≤ x xs[rank xs i] := by
      by_cases heq : cut xs x y = rank xs i
      · simp [heq]
      · exact List.pairwise_iff_getElem.mp hs _ _ hc h.1 (by omega)
    rw [eq] at hv
    omega

/-- A row of the sorted directory. Its inverse permutation and right cut
    values are computed once by sorting and sweeping in preprocessing. -/
def leftBin (N W : Nat) (x : Weights) (i : Nat) := rank (order N x) i / W

def rightBins (N W : Nat) (x : Weights) (y : Int) := cut (order N x) x y / W

/-- W slots suffice, including padding and duplicates. An invalid position
    yields the sentinel N. -/
def errorSlot (N W : Nat) (x : Weights) (y : Int) (s : Nat) :=
  ((order N x)[W * rightBins N W x y + s]?).getD N

theorem leftBin_lt {N W B : Nat} (x : Weights) (hw : 0 < W) (hn : N ≤ B*W)
    {i : Nat} (hi : i < N) : leftBin N W x i < B := by
  have hm : i ∈ order N x := by simpa [order] using hi
  have ht := (rank_spec hm).1
  rw [order_len] at ht
  exact (Nat.div_lt_iff_lt_mul hw).mpr (Nat.lt_of_lt_of_le ht hn)

theorem compare_or_slot {N W : Nat} {x : Weights} {i : Nat}
    (hw : 0 < W) (hi : i < N) (y : Int) :
    (leftBin N W x i < rightBins N W x y ↔ x i ≤ y) ∨
      ∃ s < W, errorSlot N W x y s = i := by
  have hm : i ∈ order N x := by simpa [order] using hi
  have he := cut_spec hm (order_sorted N x) y
  let a := rank (order N x) i
  let b := cut (order N x) x y
  by_cases h : a/W = b/W
  · refine Or.inr ⟨a % W, Nat.mod_lt a hw, ?_⟩
    unfold errorSlot rightBins
    have hslot : W * (b/W) + a%W = a := by rw [← h, Nat.div_add_mod]
    rw [hslot, (rank_spec hm).2]
    rfl
  · left
    rw [← he]
    change a/W < b/W ↔ a < b
    constructor
    · intro hlt
      by_cases ab : a < b
      · exact ab
      · have hv : b/W ≤ a/W := Nat.div_le_div_right (by omega)
        omega
    · intro hlt
      have hv : a/W ≤ b/W := Nat.div_le_div_right (by omega)
      omega

def diff (P : Prefixes) (p c i : Nat) : Int := (P c i : Int) - (P p i : Int)

def lhs (P : Prefixes) (p c a i : Nat) : Int := diff P p c i + (a : Int)

theorem shift_spec {A : List Nat} {l r : Nat} (hlr : l ≤ r) (keys : Keys)
    (p c a : Nat) :
    let P := prefixCount A keys
    lhs P p c a l ≤ diff P p c r ↔ score P l r p + a ≤ score P l r c := by
  have h : ∀ i, prefixCount A keys i l ≤ prefixCount A keys i r := by
    intro i
    unfold prefixCount
    have e : A.take r = A.take l ++ (A.drop l).take (r-l) := by
      rw [← List.take_add, Nat.add_sub_of_le hlr]
    rw [e, List.count_append]
    omega
  have hp := h p
  have hc := h c
  dsimp only [lhs, diff, score]
  omega

end RangeMode.Bucket
