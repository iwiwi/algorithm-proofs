module

public import RangeMode.AgSort

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Positions (key ord)
open Ladder (order)

def isLast (A : List Nat) (i : Nat) := decide (ord A i+1=A.count (key A i))

theorem last_iff {A : List Nat} {i : Nat} (hi : i<A.length) :
    isLast A i ↔ key A i ∉ A.drop (i+1) := by
  have h := List.count_append (a:=key A i) (l₁:=A.take (i+1)) (l₂:=A.drop (i+1))
  rw [List.take_append_drop,Positions.step hi,ite_eq_left rfl] at h
  rw [isLast,decide_eq_true_eq,ord,←List.count_eq_zero]; omega

theorem last_suffix (A : List Nat) (i : Nat) (xs : List Nat) (he : A.drop i=xs) :
    ((List.range' i xs.length).filter (isLast A)).map (key A)=heavy A 0 xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have hi : i<A.length := by
      have := congrArg List.length he
      rw [List.length_drop,List.length_cons] at this; omega
    rw [List.drop_eq_getElem_cons hi,List.cons.injEq] at he
    have hx := (Positions.key_eq hi).trans he.1
    have hm : 0<A.count x := List.count_pos_iff.mpr
      (he.1 ▸ List.getElem_mem hi)
    rw [List.length_cons,List.range'_succ,List.filter_cons,heavy]
    have hh := last_iff hi
    rw [hx,he.2] at hh
    by_cases h : x∈xs
    · rw [ite_eq_right (by exact fun t => hh.mp t h),ite_eq_right (by simp [h])]
      exact ih _ he.2
    rw [ite_eq_left (hh.mpr h),ite_eq_left ⟨hm,h⟩,List.map_cons,hx,ih _ he.2]

theorem last_heavy (A : List Nat) :
    ((List.range A.length).filter (isLast A)).map (key A)=heavy A 0 A := by
  rw [List.range_eq_range']; exact last_suffix _ _ _ rfl

def lessCommon (A : List Nat) (i : Nat) := A.length-A.count (key A i)
def leaders (A : List Nat) :=
  (sortedIdx A.length (lessCommon A) (A.length.log2+1)).filter (isLast A)

theorem leaders_bound {A : List Nat} {i : Nat} (hi : i∈leaders A) : i<A.length :=
  sorted_bound (List.mem_filter.mp hi).1

theorem leaders_length (A : List Nat) : (leaders A).length≤A.length := by
  have hm := (sorted_perm A.length (lessCommon A) (A.length.log2+1)).length_eq
  rw [List.length_range] at hm
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq hm)

theorem leaders_order (A : List Nat) : (leaders A).map (key A)=Ladder.order A := by
  have hk : ∀ i<A.length, lessCommon A i<2^(A.length.log2+1) :=
    fun _ _ => Nat.lt_of_le_of_lt (Nat.sub_le ..) Nat.lt_log2_self
  rw [leaders,sorted_filter hk,Ladder.order,←last_heavy]
  apply List.map_mergeSort
  intro x _ y _
  have h₁ : A.count (key A x)≤A.length := List.count_le_length
  have h₂ : A.count (key A y)≤A.length := List.count_le_length
  unfold compareKey lessCommon; apply decide_eq_decide.mpr; omega

end RangeMode.AG
