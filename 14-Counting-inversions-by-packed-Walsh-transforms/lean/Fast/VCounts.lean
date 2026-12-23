module

public import Fast.Sorting

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

/-- Number of larger quotients in a preceding list. -/
def above (xs : List ℕ) (b x : ℕ) := greater b xs (x/b)

/-- Contribution from quotients in a group of size d, queried at quotient u. -/
def piece (xs : List ℕ) (b d u : ℕ) :=
  xs.countP (fun y => decide (u/d=y/b/d ∧ u%d < y/b%d))

/-- Ordinal of the next record with quotient u. -/
def seen (xs : List ℕ) (b u : ℕ) := xs.countP (fun y => y/b == u)

def value (xs : List ℕ) (i : ℕ) := xs[i]?.getD 0
def atScale (xs : List ℕ) (b i : ℕ) := above (xs.take i) b (value xs i)

variable {b d e k x y i j u : ℕ} {xs ys : List ℕ}

theorem snoc (hi : i < xs.length) :
    xs.take (i+1) = xs.take i ++ [value xs i] := by
  rw [List.take_succ_eq_append_getElem hi,value,List.getElem?_eq_getElem hi]
  rfl

theorem value_mem (hi : i < xs.length) : value xs i ∈ xs := by
  simp [value,List.getElem?_eq_getElem hi]

theorem above_bound (xs : List ℕ) (b x : ℕ) : above xs b x ≤ xs.length :=
  List.countP_le_length

theorem above_split (xs : List ℕ) (b d x : ℕ) :
    above xs b x = above xs (b*d) x + piece xs b d (x/b) := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    have h := lt_split (y:=x/b) (x:=y/b) (b:=d)
    simp only [above,greater,piece,List.countP_cons,decide_eq_true_eq,
      ← Nat.div_div_eq_div_mul] at *
    split_ifs <;> omega

theorem above_drop (xs : List ℕ) (b x : ℕ) : above xs b x ≤ above xs 1 x := by
  have h := above_split xs 1 b x
  rw [one_mul] at h
  omega

theorem piece_append (xs : List ℕ) (b d u y : ℕ) :
    piece (xs++[y]) b d u = piece xs b d u +
      (if u/d=y/b/d ∧ u%d<y/b%d then 1 else 0) := by
  simp [piece]

theorem seen_append (xs : List ℕ) (b u y : ℕ) :
    seen (xs++[y]) b u = seen xs b u + (if y/b=u then 1 else 0) := by
  simp [seen]

theorem seen_row (xs : List ℕ) (b d u : ℕ) :
    (row xs b d u).length = seen xs (b*d) u := by
  rw [row_eq,List.length_map,seen,List.countP_eq_length_filter]

theorem atScale_one (xs : List ℕ) (i : ℕ) (hi : i ≤ xs.length) :
    atScale xs 1 i = total i (fun j => if value xs i < value xs j then 1 else 0) := by
  unfold atScale
  generalize value xs i = x
  induction i with
  | zero => simp [above,greater]
  | succ i ih =>
    rw [snoc hi,total_succ,← ih (by omega)]
    simp [above,greater]

theorem atScale_sum (xs : List ℕ) (i : ℕ) (hi : i ≤ xs.length) :
    total i (atScale xs 1) = count (xs.take i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [total_succ,ih (by omega),snoc hi]
    have h := cross_cons (xs.take i) [] (value xs i) 1
    have z (ys : List ℕ) : cross (fun x y => decide (y < x)) ys [] = 0 := by
      induction ys <;> simp [cross, *]
    simp [classify,z] at h
    simp [count,pairs_append,pairs,atScale,above,h]

theorem atScale_pad (xs : List ℕ) (N : ℕ) (hi : i < xs.length) :
    atScale (padded xs N) 1 i = atScale xs 1 i := by
  simp only [atScale,padded,value,List.take_append_of_le_length hi.le,List.getElem?_append_left hi]

theorem atScale_end (hp : xs.Perm (List.range k)) (i : ℕ) :
    atScale xs k i = 0 := by
  have hz : ∀ y ∈ xs.take i, y/k = 0 := by
    intro y hy
    exact Nat.div_eq_of_lt (List.mem_range.mp (hp.mem_iff.mp (List.mem_of_mem_take hy)))
  simp only [atScale,above,greater]
  apply List.countP_eq_zero.mpr
  intro y hy
  simp [hz y hy]

end Fast.Vec
