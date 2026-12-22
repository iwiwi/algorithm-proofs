module

public import RangeMode.AgEarliest

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Fringe Ladder

theorem peak_trim (A : List Nat) (l r : Nat) : peak A l (min r A.length)=peak A l r := by
  apply Nat.le_antisymm (peak_mono A _ (by omega))
  have hu := upper A l (min r A.length) (topKey A l r)
  change freq A l r (topKey A l r) ≤ _
  by_cases h : r≤A.length
  · rw [Nat.min_eq_left h] at hu ⊢ <;> assumption
  rw [Nat.min_eq_right (by omega : A.length≤r)] at hu ⊢
  unfold freq slice at *
  rw [List.take_of_length_le (by rw [List.length_drop]; omega : (A.drop l).length≤r-l)]
  rwa [List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _ : (A.drop l).length≤A.length-l)] at hu

theorem ceilBlock {B : Nat} (hB : 0<B) (u j : Nat) :
    (u+B-1)/B≤j ↔ u≤j*B := by
  rw [←Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hB,Nat.succ_mul]
  omega

def blockEnd (z : Path) (n u : Nat) := if u≤n then min z.q ((u+z.B-1)/z.B) else z.q

theorem path_beyond {z : Path} {A : List Nat} {i : Nat} (hi : A.length≤i*z.B)
    (k : Nat) : z.path A k i=z.q := by
  apply Nat.le_antisymm ((z.path_ok A k).bound i)
  by_cases hh : z.path A k i<z.q
  · have hb := (Path.first_spec (A:=A) (i:=i) hh (k+1)).mp (Nat.le_refl _)
    unfold Path.raw at hb
    rw [←peak_trim,empty_peak A (by omega)] at hb
    omega
  omega

theorem path_soon {z : Path} {A : List Nat} {i k d : Nat}
    (hB : 0<z.B) (hk : k<z.F) (hd : A.length≤2^d) (hi : i*z.B<A.length) :
    z.path A k i=blockEnd z A.length (soon A (k+1) d (i*z.B)) := by
  have ht (j) (hj : j<z.q) :
      z.path A k i≤j ↔ blockEnd z A.length (soon A (k+1) d (i*z.B))≤j := by
    rw [Path.path,Path.first_spec hj,Path.raw,←peak_trim,blockEnd]
    have he := soon_peak (by omega : 0<k+1) hi (by omega : min (j*z.B) A.length≤A.length) hd
    rw [Nat.le_min, and_iff_right (show k+1≤2^z.h from hk),←he]
    by_cases hh : soon A (k+1) d (i*z.B)≤A.length
    · rw [ite_eq_left hh]
      have he' := ceilBlock hB (soon A (k+1) d (i*z.B)) j
      omega
    rw [ite_eq_right hh]; omega
  have ha := (z.path_ok A k).bound i
  have hb : blockEnd z A.length (soon A (k+1) d (i*z.B))≤z.q := by unfold blockEnd; split <;> omega
  apply Nat.le_antisymm
  · by_cases hh : blockEnd z A.length (soon A (k+1) d (i*z.B))<z.q
    · exact (ht _ hh).mpr (Nat.le_refl _)
    omega
  by_cases hh : z.path A k i<z.q
  · exact (ht _ hh).mp (Nat.le_refl _)
  omega

end RangeMode.AG
