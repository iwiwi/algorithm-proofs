module

public import RangeMode.AgTableScan

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Positions (key ord count_diff)
open Threshold (reach reach_spec)
open Fringe

def finishAt (A : List Nat) (f j : Nat) :=
  if ord A j+f≤A.count (key A j) then reach (key A j) (ord A j+f) A
  else A.length+1

theorem finish_iff {A : List Nat} {f j r : Nat} (hf : 0<f) (hr : r≤A.length) :
    finishAt A f j≤r ↔ j<r ∧ f≤freq A j r (key A j) := by
  have ht := (List.take_sublist r A).count_le (a:=key A j)
  unfold finishAt ord
  by_cases hj : j<r
  · have he := count_diff A (key A j) (Nat.le_of_lt hj)
    unfold freq
    split
    · rw [reach_spec hr]; omega
    omega
  have he := count_diff A (key A j) (Nat.le_of_not_lt hj)
  split
  · rw [reach_spec hr]; omega
  omega

def soon (A : List Nat) (f : Nat) : Nat → Tape
  | 0 => finishAt A f
  | d+1 => fun j => min (soon A f d j)
      (if j+2^d<A.length then soon A f d (j+2^d) else A.length+1)

theorem soon_iff {A : List Nat} {f j r : Nat} (hr : r≤A.length) (hj : j<A.length) (d : Nat) :
    soon A f d j≤r ↔ ∃ k, j≤k ∧ k<j+2^d ∧ k<A.length ∧ finishAt A f k≤r := by
  induction d generalizing j with
  | zero =>
    rw [soon,Nat.pow_zero]
    constructor
    · exact fun h => ⟨j,by omega,by omega,hj,h⟩
    rintro ⟨k,ha,hb,_,hk⟩
    rwa [show j=k by omega]
  | succ d ih =>
    rw [soon,show ∀ x y : Nat, min x y≤r ↔ x≤r ∨ y≤r from fun _ _ => by omega,ih hj,Nat.pow_succ]
    split
    · rename_i ht
      rw [ih ht]
      constructor
      · rintro (⟨k,ha,hb,hc,hk⟩|⟨k,ha,hb,hc,hk⟩) <;> exact ⟨k,by omega,by omega,hc,hk⟩
      rintro ⟨k,ha,hb,hc,hk⟩
      by_cases hh : k<j+2^d
      · exact .inl ⟨k,ha,hh,hc,hk⟩
      exact .inr ⟨k,by omega,by omega,hc,hk⟩
    constructor
    · rintro (⟨k,ha,hb,hc,hk⟩|ht)
      · exact ⟨k,ha,by omega,hc,hk⟩
      omega
    rintro ⟨k,ha,hb,hc,hk⟩
    exact .inl ⟨k,ha,by omega,hc,hk⟩

theorem soon_peak {A : List Nat} {f l r d : Nat} (hf : 0<f) (hl : l<A.length)
    (hr : r≤A.length) (hd : A.length≤2^d) :
    soon A f d l≤r ↔ f≤peak A l r := by
  rw [soon_iff hr hl]
  constructor
  · rintro ⟨k,ha,_,_,hk⟩
    obtain ⟨hb,hc⟩ := (finish_iff hf hr).mp hk
    have hu := upper A l r (key A k)
    rw [freq_add A _ ha (Nat.le_of_lt hb)] at hu
    omega
  intro h
  have hs : l<r := by
    by_cases h' : l<r
    · exact h'
    rw [empty_peak A (by omega : r≤l)] at h
    omega
  obtain ⟨k,ha,hb,hc,he⟩ := first_hit (Nat.le_of_lt hs) (Nat.le_refl r) hr (Nat.lt_of_lt_of_le hf h)
  refine ⟨k,ha,by omega,by omega,(finish_iff hf hr).mpr ⟨hb,?_⟩⟩
  rw [hc,he]
  exact h

end RangeMode.AG
