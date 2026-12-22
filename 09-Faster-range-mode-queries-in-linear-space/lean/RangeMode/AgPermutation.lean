module

public import RangeMode.AgPacketWalk

@[expose] public section

namespace RangeMode.AG
open Bulk Digits

def radix (t : Tile) (z : Nat) := t.R*t.D*z

def blockDigit (t : Tile) (z j x : Nat) :=
  j/radix t z^x%radix t z

/-- During the forward pass the lane digits are appended from
the high end of the input address. -/
def lanePrefix (t : Tile) (z k b j : Nat) : Nat → Nat
  | 0 => b
  | i+1 => pair z (lanePrefix t z k b j i) (blockDigit t z j (k-(i+1))%z)

/-- In the return pass row and column digits are appended from the
low end. The remaining prefix specifies the recursive input lane. -/
def unwind (t : Tile) (z k r b j i : Nat) :=
  t.physical z i r (lanePrefix t z k b j (k-i)) (j%radix t z^i)

variable {t : Tile} {z k r b j i C q : Nat}

theorem unwind_zero (t : Tile) (z k r b j : Nat) :
    unwind t z k r b j 0 = (r,lanePrefix t z k b j k) := rfl

theorem unwind_eq (hj : j<radix t z^k) (r b : Nat) :
    unwind t z k r b j k = t.physical z k r b j := by
  rw [unwind,Nat.sub_self,lanePrefix,Nat.mod_eq_of_lt hj]

theorem unwind_next (hi : i<k) (t : Tile) (z r b j : Nat) :
    unwind t z k r b j (i+1) =
      (pair t.R (unwind t z k r b j i).1 (blockDigit t z j i/z/t.D),
       pair t.D (unwind t z k r b j i).2 (blockDigit t z j i/z%t.D)) := by
  have he : lanePrefix t z k b j (k-i)=
      pair z (lanePrefix t z k b j (k-(i+1))) (blockDigit t z j i%z) := by
    rw [show k-i=k-(i+1)+1 by omega,lanePrefix]
    rw [show k-(k-(i+1)+1)=i by omega]
  unfold unwind
  rw [Tile.physical,Nat.pow_succ]
  simp only [radix,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd j
    (Nat.dvd_mul_right ((t.R*t.D*z)^i) (t.R*t.D*z))]
  rw [he]
  rfl

theorem lane_lt (t : Tile) (hz : 0<z) (hb : b<C) (k j i : Nat) :
    lanePrefix t z k b j i < C*z^i := by
  induction i with
  | zero => simpa [lanePrefix] using hb
  | succ i ih =>
    rw [lanePrefix,Nat.pow_succ,←Nat.mul_assoc]
    exact pair_lt ih (Nat.mod_lt _ hz)

theorem rad_pos (t : Tile) (hz : 0<z) : 0<radix t z :=
  Nat.mul_pos (Nat.mul_pos t.hr t.hd) hz

theorem unwind_lt (t : Tile) (hz : 0<z) (hr : r<q) (hb : b<C) (hi : i≤k) (j : Nat) :
    (unwind t z k r b j i).1 < q*t.R^k ∧
    (unwind t z k r b j i).2 < C*z^k*t.D^k := by
  obtain ⟨hl,hu⟩ := t.physical_bounds (k:=i) hz hr (lane_lt t hz hb k j (k-i))
    (Nat.mod_lt j (Nat.pow_pos (rad_pos t hz)))
  rw [Nat.mul_assoc C,←Nat.pow_add,Nat.sub_add_cancel hi] at hu
  exact ⟨Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right t.hr hi)),
    Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right t.hd hi))⟩

end RangeMode.AG
