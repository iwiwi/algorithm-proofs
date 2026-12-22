module

public import RangeMode.AgRender

@[expose] public section

namespace RangeMode.AG
open Packet Bulk

def maskAt (k j : Nat) := (masks k).getD j []

variable {k j x : Nat}

theorem mask_mem (hj : j<2^k) : maskAt k j ∈ masks k := by
  rw [maskAt,getD_eq (by rw [num_masks]; exact hj)]
  exact List.getElem_mem _

theorem mask_length (hj : j<2^k) : (maskAt k j).length=k := mask_len (mask_mem hj)

theorem mask_split (hj : j<2^(k+1)) :
    maskAt (k+1) j = decide (2^k≤j) :: maskAt k (j%2^k) := by
  rw [maskAt,masks,getD_eq (by simp only [List.length_append,List.length_map,num_masks]; rw [Nat.pow_succ,Nat.mul_two] at hj; exact hj)]
  by_cases hh : j<2^k
  · rw [List.getElem_append_left (by rw [List.length_map,num_masks]; exact hh),
      List.getElem_map,decide_eq_false (Nat.not_le.mpr hh),Nat.mod_eq_of_lt hh,
      maskAt,getD_eq (by rw [num_masks]; exact hh)]
  rw [Nat.pow_succ,Nat.mul_two] at hj
  have hl := Nat.le_of_not_lt hh
  rw [List.getElem_append_right (by rw [List.length_map,num_masks]; exact hl),
    List.getElem_map,decide_eq_true hl,Nat.mod_eq_sub_mod hl,Nat.mod_eq_of_lt (by omega),
    maskAt,getD_eq (by rw [num_masks]; omega)]
  simp only [List.length_map,num_masks]

def testDigit (j r : Nat) := decide (2^r ≤ j%2^(r+1))

theorem mask_bit (hj : j<2^k) (hx : x<k) :
    (maskAt k j).getD x false = testDigit j (k-1-x) := by
  induction k generalizing j x with
  | zero => omega
  | succ k ih =>
    rw [mask_split hj]
    cases x with
    | zero => simp [List.getD,testDigit,Nat.mod_eq_of_lt hj]
    | succ x =>
      have hp : 0<2^k := Nat.pow_pos (by decide)
      rw [List.getD_cons_succ,ih (Nat.mod_lt _ hp) (by omega)]
      have hd : 2^(k-1-x+1) ∣ (2:Nat)^k := Nat.pow_dvd_pow _ (by omega)
      rw [testDigit,Nat.mod_mod_of_dvd _ hd,testDigit,show k+1-1-(x+1)=k-1-x by omega]

theorem path_digit (q : Tile) (hx : x<k) (c : Nat) :
    (q.paths k c).getD x 0 = c/q.M^x%q.M := by
  induction k generalizing x c with
  | zero => omega
  | succ k ih =>
    rw [Tile.paths]
    cases x with
    | zero => simp [List.getD]
    | succ x =>
      rw [List.getD_cons_succ,ih (by omega),Nat.div_div_eq_div_mul,Nat.pow_succ']

end RangeMode.AG
