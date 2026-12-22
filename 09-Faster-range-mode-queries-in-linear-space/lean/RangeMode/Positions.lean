module

public import RangeMode.Layout
public import RangeMode.Combine

@[expose] public section

/-! A single occurrence array sorted by key and then by position. Each
input position carries the original key, the base and length of its list,
and its 0-based ordinal there. Occurrences are stored as end boundaries.
Definitions of entries are specifications for a stable sorting pass. -/
namespace RangeMode.Positions
open Thin

def key (A : List Nat) (i : Nat) := A[i]?.getD 0
def base (A : List Nat) (x : Nat) := A.countP (fun y => decide (y < x))
def ord (A : List Nat) (i : Nat) := (A.take i).count (key A i)
def owns (A : List Nat) (j x : Nat) :=
  decide (base A x ≤ j ∧ j < base A x + A.count x)

def endAt (A : List Nat) (j : Nat) : Nat :=
  let x := (A.find? (owns A j)).getD 0
  Threshold.reach x (j-base A x+1) A

theorem key_eq {A : List Nat} {i : Nat} (hi : i < A.length) : key A i = A[i] := by
  simp [key,List.getElem?_eq_getElem hi]

theorem step {A : List Nat} {i : Nat} (hi : i < A.length) (x : Nat) :
    (A.take (i+1)).count x = (A.take i).count x + if key A i = x then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hi,key_eq hi,List.count_append]
  simp [List.count_cons]

theorem ord_lt {A : List Nat} {i : Nat} (hi : i < A.length) : ord A i < A.count (key A i) := by
  have ht := (List.take_sublist (i+1) A).count_le (key A i)
  rw [step hi,ite_eq_left rfl] at ht
  exact ht

theorem fits (A : List Nat) (x : Nat) : base A x + A.count x ≤ A.length := by
  induction A with
  | nil => simp [base]
  | cons a A ih =>
    unfold base at *
    simp only [List.countP_cons, List.count_cons, List.length_cons, decide_eq_true_eq,beq_iff_eq]
    split <;> split <;> omega

theorem ordered (A : List Nat) {x y : Nat} (h : x < y) :
    base A x + A.count x ≤ base A y := by
  induction A with
  | nil => simp [base]
  | cons a A ih =>
    unfold base at *
    simp only [List.countP_cons, List.count_cons, decide_eq_true_eq,beq_iff_eq]
    split <;> split <;> split <;> omega

theorem endAt_eq {A : List Nat} {x k : Nat} (hk : k < A.count x) :
    endAt A (base A x+k) = Threshold.reach x (k+1) A := by
  have hx : x ∈ A := List.count_pos_iff.mp (by omega)
  have ho : owns A (base A x+k) x = true := by simp [owns,hk]
  have he : A.find? (owns A (base A x+k)) = some x := by
    cases h : A.find? (owns A (base A x+k)) with
    | none => exact False.elim (List.find?_eq_none.mp h x hx ho)
    | some y =>
      have hy := List.find?_some h
      simp [owns] at hy
      have hxy : x = y := by
        rcases Nat.lt_trichotomy x y with hl | e | hr
        · have ht := ordered A hl; omega
        · exact e
        · have ht := ordered A hr; omega
      rw [hxy]
  simp [endAt,he]

def words (n : Nat) := n+(n+(n+(n+n)))

def write (A : List Nat) : Mem :=
  let n := A.length
  append n (fun i => key A i)
    (append n (fun i => base A (key A i))
      (append n (fun i => A.count (key A i))
        (append n (fun i => ord A i) (fun j => endAt A j))))

structure Access where
  item : Nat → Nat
  start : Nat → Nat
  size : Nat → Nat
  idx : Nat → Nat
  atEnd : Nat → Nat

def read (n : Nat) (mem : Mem) : Access :=
  let a := view mem n
  let b := view a n
  let c := view b n
  let d := view c n
  ⟨fun i => (mem i).toNat, fun i => (a i).toNat, fun i => (b i).toNat,
   fun i => (c i).toNat, fun j => (d j).toNat⟩

structure Correct (A : List Nat) (a : Access) : Prop where
  item : ∀ i, i < A.length → a.item i = key A i
  start : ∀ i, i < A.length → a.start i = base A (key A i)
  size : ∀ i, i < A.length → a.size i = A.count (key A i)
  idx : ∀ i, i < A.length → a.idx i = ord A i
  atEnd : ∀ x k, k < A.count x → a.atEnd (base A x+k) = Threshold.reach x (k+1) A

theorem read_correct {A : List Nat} {mem : Mem}
    (hm : Agrees (words A.length) mem (write A)) : Correct A (read A.length mem) := by
  have h1 := right_part hm
  have h2 := right_part h1
  have h3 := right_part h2
  constructor
  · intro i hi; simp only [read,left_part hm i hi, Int.toNat_natCast]
  · intro i hi; simp only [read,left_part h1 i hi, Int.toNat_natCast]
  · intro i hi; simp only [read,left_part h2 i hi, Int.toNat_natCast]
  · intro i hi; simp only [read,left_part h3 i hi, Int.toNat_natCast]
  · intro x k hk
    have hf := fits A x
    have hj : base A x + k < A.length := by omega
    simp only [read,right_part h3 _ hj, Int.toNat_natCast,endAt_eq hk]

def ahead (a : Access) (r i t : Nat) : Bool :=
  if a.idx i + t < a.size i then decide (a.atEnd (a.start i+(a.idx i+t)) ≤ r) else false

def behind (a : Access) (l i t : Nat) : Bool :=
  if t ≤ a.idx i then decide (l < a.atEnd (a.start i+(a.idx i-t))) else false

theorem count_diff {l r : Nat} (A : List Nat) (x : Nat) (hlr : l ≤ r) :
    (A.take r).count x = (A.take l).count x + (slice A l r).count x := by
  have e : A.take r = A.take l ++ (A.drop l).take (r-l) := by
    rw [← List.take_add, Nat.add_sub_of_le hlr]
  rw [e, List.count_append]
  rfl

theorem ahead_iff {A : List Nat} {a : Access} (ha : Correct A a) {i r : Nat}
    (hir : i < r) (hr : r ≤ A.length) (t : Nat) :
    ahead a r i t = true ↔ t < (slice A i r).count (key A i) := by
  have hi := Nat.lt_of_lt_of_le hir hr
  have ht := count_diff A (key A i) (Nat.le_of_lt hir)
  have hl := (List.take_sublist r A).count_le (key A i)
  rw [ahead,ha.idx i hi,ha.size i hi,ha.start i hi]
  split
  · rename_i hk
    rw [ha.atEnd _ _ hk,decide_eq_true_eq, Threshold.reach_spec hr]
    unfold ord at *
    omega
  · unfold ord at *
    simp only [Bool.false_eq_true,false_iff]
    omega

theorem behind_iff {A : List Nat} {a : Access} (ha : Correct A a) {i l : Nat}
    (hli : l ≤ i) (hi : i < A.length) (t : Nat) :
    behind a l i t = true ↔ t < (slice A l (i+1)).count (key A i) := by
  have ht := count_diff A (key A i) (show l ≤ i+1 by omega)
  rw [step hi,ite_eq_left rfl] at ht
  have hl : l ≤ A.length := by omega
  rw [behind,ha.idx i hi,ha.start i hi]
  split
  · have hk := ord_lt hi
    rw [ha.atEnd (key A i) (ord A i - t) (by omega),decide_eq_true_eq,
      ← Nat.not_le,Threshold.reach_spec hl]
    unfold ord at *
    omega
  · unfold ord at *
    simp only [Bool.false_eq_true,false_iff]
    omega

end RangeMode.Positions
