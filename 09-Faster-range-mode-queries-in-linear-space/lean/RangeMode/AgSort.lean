module

public import RangeMode.AgStable

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Concrete (Before)

def samples (n : Nat) (k : Tape) := (List.range n).map k
def sortedIdx (n : Nat) (k : Tape) (d : Nat) := digitsOrder (samples n k) d

theorem sample_len (n : Nat) (k : Tape) : (samples n k).length=n := by simp [samples]

theorem sample_get {n j : Nat} (hj : j<n) (k : Tape) :
    Positions.key (samples n k) j=k j := nth_map_range hj k

theorem sorted_perm (n : Nat) (k : Tape) (d : Nat) :
    (sortedIdx n k d).Perm (List.range n) := by
  simpa only [sample_len] using! (digits_order (samples n k) d).perm

theorem sorted_bound {n j d : Nat} {k : Tape} (h : j∈sortedIdx n k d) : j<n :=
  List.mem_range.mp ((sorted_perm n k d).mem_iff.mp h)

theorem sorted_before {n d : Nat} {k : Tape} (hk : ∀ i<n, k i<2^d) :
    (sortedIdx n k d).Pairwise (Before k) := by
  have hm : ∀ x∈samples n k, x<2^d := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact hk i (List.mem_range.mp hi)
  have ht := (digits_order (samples n k) d).full hm
  apply ht.imp_of_mem
  intro i j hi hj
  unfold Before
  rw [sample_get (sorted_bound hi),sample_get (sorted_bound hj)]
  exact id

theorem sorted_filter {n d : Nat} {k : Tape} (hk : ∀ i<n, k i<2^d) (p : Nat → Bool) :
    (sortedIdx n k d).filter p=((List.range n).filter p).mergeSort (compareKey k) :=
  stable_eq k (List.pairwise_lt_range.filter _) ((sorted_perm n k d).filter _)
    ((sorted_before hk).filter p)

variable {I : Type} {e : Env I} {n d z : I → Nat} {k : I → Tape}

theorem sorted_write (he : Room e) (hn : Know e n) (hd : Know e d)
    (hk : Access e n k (fun _ => 0)) (hs : ∀ i, 2*n i+1≤z i) :
    Produces e (fun i => sortedIdx (n i) (k i) (d i)) (fun i => digitSteps (n i) (d i)) z := by
  have ha : RandomKeys e (fun i => samples (n i) (k i)) := by
    constructor
    intro J g f j hf hj hi
    simp only [sample_len] at hi
    exact (hk.get hf hj hi).congr (fun i => (sample_get (hi i) _).symm)
  have hu := sort_digits ha he (hn.congr (fun _ => (sample_len ..).symm)) hd
    (z:=z) (by simpa only [sample_len] using hs)
  simpa only [sample_len] using! hu

end RangeMode.AG
