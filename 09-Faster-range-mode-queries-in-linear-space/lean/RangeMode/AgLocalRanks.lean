module

public import RangeMode.AgDeskBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe
open Dense (rank atRank)
open Concrete (Before)

theorem rank_mass {d j : Nat} (f : Nat → Int) (hj : j≤d) :
    Deep.weight d (fun k => decide (rank d f k<j))=j := by
  let S := fun k => decide (rank d f k<j)
  have hm : Deep.weight d S≤j := by
    apply Deep.inject_count (rank d f)
    · exact fun _ _ hk => of_decide_eq_true hk
    exact fun _ hi _ hl _ _ he => rank_inj hi hl he
  have hh : Deep.weight d (fun i => !S i)≤d-j := by
    have hu (k : Nat) (h : (!S k)=true) : j≤rank d f k := by simpa [S] using h
    apply Deep.inject_count (fun i => rank d f i-j)
    · intro i hi h
      have := hu _ h; have := (Dense.rank_eq hi f).1; omega
    intro i hi k hk ha hb he
    exact rank_inj hi hk (f:=f) (by have := hu _ ha; have := hu _ hb; omega)
  have := weight_complement d S
  change Deep.weight d S=j; omega

def asSigned (v : Tape) := fun i => (v i : Int)

theorem stable_nat {n b : Nat} {k : Tape} (hk : ∀ j<n, k j<2^b) :
    (Dense.sorted n (asSigned k)).Pairwise (Before k) := by
  have h : compareKey k=(fun i j => decide (asSigned k i≤asSigned k j)) := by
    funext i j; simp [compareKey,asSigned]
  have he := stable_eq k List.pairwise_lt_range (sorted_perm ..) (sorted_before hk)
  rw [h] at he
  unfold Dense.sorted; rw [←he]; exact sorted_before hk

def precedes (k : Tape) (j i : Nat) := decide (k i<k j) || decide (k i=k j) && decide (i<j)

theorem rank_count {n b j : Nat} {k : Tape} (hk : ∀ i<n, k i<2^b) (hj : j<n) :
    Deep.weight n (precedes k j)=rank n (asSigned k) j := by
  have hu := Dense.rank_eq hj (asSigned k)
  refine Eq.trans ?_ (rank_mass (asSigned k) (Nat.le_of_lt hu.1))
  apply total_congr
  intro i hi
  have hv := Dense.rank_eq hi (asSigned k)
  have he := indexed_lt (stable_nat hk) (r:=rank n (asSigned k) i) (j:=rank n (asSigned k) j)
    (by rw [Dense.sorted_len]; exact hv.1) (by rw [Dense.sorted_len]; exact hu.1)
  change _ ↔ Before _ (atRank n (asSigned k) _) (atRank n (asSigned k) _) at he
  rw [hv.2,hu.2] at he
  apply congrArg bit
  simp [precedes,he,Before]

theorem rank_inverse {n j : Nat} (f : Nat → Int) (hj : j<n) :
    Directory.champion (fun i => bit (decide (rank n f i=j))) n=atRank n f j := by
  have hn : ∃ k<n, rank n f k=j := by
    apply Classical.byContradiction; intro h
    have ht : j+1≤j := by
      refine Nat.le_trans (Nat.le_of_eq (rank_mass f (j:=j+1) hj).symm)
        (Nat.le_trans ?_ (Nat.le_of_eq (rank_mass f (Nat.le_of_lt hj))))
      apply total_le
      intro k hk
      have hh : rank n f k≠j := fun he => h ⟨k,hk,he⟩
      simp only [show rank n f k<j+1 ↔ rank n f k<j by omega]; exact Nat.le_refl _
    omega
  obtain ⟨k,hk,he⟩ := hn
  let u := fun i => bit (decide (rank n f i=j))
  obtain ⟨hl,hv⟩ := Directory.champion_spec (Nat.zero_lt_of_lt hj) u
  have hb := hv k hk
  have hu : rank n f (Directory.champion u n)=j := by
    by_cases hu : rank n f (Directory.champion u n)=j
    · exact hu
    change bit (decide (rank n f k=j))≤bit (decide (rank n f (Directory.champion u n)=j)) at hb
    simp [he,hu,bit] at hb
  have hm := (Dense.rank_eq hl f).2
  rw [hu] at hm; exact hm.symm

end RangeMode.AG
