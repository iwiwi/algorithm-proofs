module

public import RangeMode.AgProbes

@[expose] public section

namespace RangeMode.AG
open RAM Machine

def nth (xs : List Nat) (j : Nat) := xs[j]?.getD 0
def recode (xs : List Nat) := xs.length :: xs
def spill (m : Tape) (d : Nat) (xs : List Nat) := paint m d xs.length (nth xs)

theorem nth_in {xs : List Nat} {j : Nat} (h : j<xs.length) : nth xs j=xs[j] := by
  simp [nth,h]

theorem spill_take {m : Tape} {d i : Nat} {xs : List Nat} (hi : i<xs.length) :
    spill m d xs (d+i)=nth xs i := paint_take hi

theorem spill_prefix {m : Tape} {d l : Nat} {xs : List Nat} (h : l≤d) :
    EqTo l (spill m d xs) m := paint_prefix h

theorem spill_nil (m : Tape) (d : Nat) : spill m d []=m := paint_zero _ _ _

theorem spill_cons (m : Tape) (d x : Nat) (xs : List Nat) :
    spill m d (x::xs) = spill (put m d x) (d+1) xs := by
  funext i
  by_cases h : i=d
  · subst i
    simp [spill,paint,put,nth,show ¬d+1≤d by omega]
  by_cases hi : d<i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    have he : d+1+j-d=j+1 := by omega
    simp only [spill,paint,List.length_cons,put,he,ite_eq_right h]
    simp [nth,show d+1+j-(d+1)=j by omega,show d≤d+1+j by omega,
      show d+1+j<d+(xs.length+1) ↔ d+1+j<d+1+xs.length by omega]
  simp [spill,paint,put,h,show ¬d≤i by omega,show ¬d+1≤i by omega]

theorem spill_append (m : Tape) (d : Nat) (xs ys : List Nat) :
    spill m d (xs++ys) = spill (spill m d xs) (d+xs.length) ys := by
  induction xs generalizing m d with
  | nil => simp [spill_nil]
  | cons x xs ih =>
    rw [List.cons_append,spill_cons,ih,spill_cons,List.length_cons]
    rw [show d+1+xs.length=d+(xs.length+1) by omega]

theorem spill_one (m : Tape) (d x : Nat) : spill m d [x]=put m d x := by
  rw [spill_cons,spill_nil]

theorem put_spill (m : Tape) (d i x : Nat) (xs : List Nat) (hi : i<d) :
    put (spill m d xs) i x = spill (put m i x) d xs := by
  funext j
  by_cases hj : j=i
  · subst j
    simp [put,spill,paint,show ¬i≥d by omega]
  simp only [put,spill,paint,ite_eq_right hj]

theorem put_put (m : Tape) (d x y : Nat) : put (put m d x) d y=put m d y := by
  funext j
  by_cases h : j=d <;> simp [put,h]

theorem spill_header (m : Tape) (d x y : Nat) (xs : List Nat) :
    put (spill m d (x::xs)) d y=spill m d (y::xs) := by
  rw [spill_cons,put_spill _ _ _ _ _ (by omega),put_put,spill_cons]

theorem spill_start (m : Tape) (d x : Nat) (xs : List Nat) :
    spill m d (x::xs) d=x := by
  rw [spill_cons,spill_prefix (Nat.le_refl _) d (by omega)]
  simp [put]

end RangeMode.AG
