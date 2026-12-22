module

public import RangeMode.AgRadix

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Concrete (Before)

def compareKey (k : Tape) (a b : Nat) := decide (k a≤k b)
def sameKey (k : Tape) (t i : Nat) := decide (k i=t)

theorem compare_trans (k : Tape) (a b c : Nat)
    (hab : compareKey k a b) (hbc : compareKey k b c) : compareKey k a c :=
  decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))

theorem compare_total (k : Tape) (a b : Nat) :
    compareKey k a b || compareKey k b a := by
  simp only [compareKey,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem stable_filter (k : Tape) (xs : List Nat) (v : Nat) :
    (xs.mergeSort (compareKey k)).filter (sameKey k v) = xs.filter (sameKey k v) := by
  let p := sameKey k v
  have hl : (xs.filter p).Pairwise (fun a b => compareKey k a b = true) := by
    apply List.pairwise_iff_forall_sublist.mpr
    intro a b h
    have ha : p a := (List.mem_filter.mp (h.subset (by simp : a∈[a,b]))).2
    have hb : p b := (List.mem_filter.mp (h.subset (by simp : b∈[a,b]))).2
    simp only [p,sameKey,compareKey,decide_eq_true_eq] at *
    omega
  have he := List.sublist_mergeSort (compare_trans k) (compare_total k)
    hl List.filter_sublist
  have hf := he.filter p
  rw [List.filter_eq_self.mpr (fun _ hi => (List.mem_filter.mp hi).2)] at hf
  exact (hf.eq_of_length ((List.mergeSort_perm xs (compareKey k)).filter p).length_eq.symm).symm

theorem stable_sort (k : Tape) {xs : List Nat} (hx : xs.Pairwise (· < ·)) :
    (xs.mergeSort (compareKey k)).Pairwise (Before k) := by
  have hs := List.pairwise_mergeSort (compare_trans k) (compare_total k) xs
  apply List.pairwise_iff_forall_sublist.mpr
  intro i j h
  have hi := List.pairwise_iff_forall_sublist.mp hs h
  have ht : k i≤k j := of_decide_eq_true hi
  rcases Nat.lt_or_eq_of_le ht with hl|hl
  · exact Or.inl hl
  have he := h.filter (sameKey k (k i))
  rw [stable_filter,List.filter_eq_self.mpr (by simp [sameKey,hl])] at he
  exact Or.inr ⟨hl,List.pairwise_iff_forall_sublist.mp (hx.filter _) he⟩

theorem stable_eq (k : Tape) {xs ys : List Nat} (hx : xs.Pairwise (· < ·))
    (hp : ys.Perm xs) (hy : ys.Pairwise (Before k)) :
    ys=xs.mergeSort (compareKey k) := by
  apply List.Perm.eq_of_pairwise _ hy (stable_sort k hx)
    (hp.trans (List.mergeSort_perm ..).symm)
  intro a b _ _ h h'; unfold Before at *; omega

end RangeMode.AG
