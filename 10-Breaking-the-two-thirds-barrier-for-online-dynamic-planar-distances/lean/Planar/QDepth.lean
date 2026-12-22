module
public import Planar.QPiece

@[expose] public section

namespace Planar.QPiece
open Planar.QCircuit.Layout

variable {p : Piece} {k : Phase} {n m d t : Nat}

def grade (n : Nat) := 128*n.log2 + 128*n/(2^n.log2)

theorem grade_lt (n : Nat) : grade n < 128*(n.log2+2) := by
  have lt : n < 2^(n.log2+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at lt
  have b : 128*n/(2^n.log2) < 256 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
  unfold grade
  omega

theorem grade_ge (hn : n ≠ 0) : 128*(n.log2+1) ≤ grade n := by
  have := Nat.log2_self_le hn
  have b : 128 ≤ 128*n/(2^n.log2) :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
  unfold grade
  omega

theorem grade_less (hn : n ≠ 0) (le : 128*m ≤ 127*n) : grade m < grade n := by
  by_cases lt : m.log2 < n.log2
  · have := grade_lt m
    have := grade_ge hn
    omega
  have l : m.log2 = n.log2 := by
    by_cases z : m = 0
    · subst m; rw [Nat.log2_zero] at *; omega
    · have h := (Nat.le_log2 hn).mpr (Nat.le_trans (Nat.log2_self_le z) (show m ≤ n by omega))
      omega
  have p := Nat.log2_self_le hn
  have e : 128*m/(2^n.log2)+1 ≤ 128*n/(2^n.log2) := by
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    have b := Nat.div_mul_le_self (128*m) (2^n.log2)
    rw [Nat.add_mul,Nat.one_mul]
    omega
  unfold grade
  rw [l]
  omega

def speed : Phase → Nat
  | .size => 100
  | .marks => 102
  | .holes => 101

def fuel (p : Piece) (k : Phase) := grade (speed k*p.h)
def height (n : Nat) := 128*(n.log2+9)

theorem fuel_le (p : Piece) (k : Phase) : fuel p k ≤ height p.h := by
  have high : speed k ≤ 102 := by cases k <;> decide
  have len : speed k*p.h < 2^(p.h.log2+1+7) := by
    have := Nat.mul_le_mul_right p.h high
    have t : p.h < 2^(p.h.log2+1) := Nat.lt_log2_self
    rw [Nat.pow_add _ _ 7]
    omega
  have eq : (speed k*p.h).log2 < p.h.log2+1+7 := by
    by_cases z : speed k*p.h = 0
    · rw [z,Nat.log2_zero]; omega
    exact (Nat.log2_lt z).mpr len
  have := grade_lt (speed k*p.h)
  unfold fuel height
  omega

def rootFactor (d : Nat) := 100000*(d+1)
def floorSize (d : Nat) := rootFactor d*rootFactor d
def area (d t : Nat) := floorSize d*(t*t)
def perimeter (d t : Nat) := floorSize d*t

def fits (p : Piece) (d t : Nat) :=
  p.h ≤ area d t ∧ p.marks ≤ perimeter d t

theorem enough (d : Nat) : 10000000000 ≤ floorSize d :=
  Nat.mul_self_le_mul_self (show 100000 ≤ rootFactor d by unfold rootFactor; omega)

theorem split_min (pos : 0 < t) (no : ¬fits p d t) : floorSize d < p.h := by
  apply Nat.lt_of_not_le
  intro small
  exact no ⟨Nat.le_trans small (Nat.le_mul_of_pos_right _ (Nat.mul_pos pos pos)),
    Nat.le_trans p.mark_bound (Nat.le_trans small (Nat.le_mul_of_pos_right _ pos))⟩

theorem volume_large (pos : 0 < t) (no : ¬fits p d t) : 12 ≤ p.h :=
  by have := enough d; have := split_min pos no; omega

theorem scaled_side (old : floorSize d ≤ n) : rootFactor d * side n ≤ 2*n := by
  apply Nat.mul_self_le_mul_self_iff.mp
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 2]
  have h : 1 ≤ n := Nat.le_trans (by have := enough d; omega : 1 ≤ floorSize d) old
  have small := (side_bounds n).2.2
  rw [Nat.max_eq_right h] at small
  have q := Nat.mul_le_mul old small
  unfold floorSize at q
  rw [Nat.mul_left_comm n 4] at q
  exact q

theorem small_jump (large : floorSize d ≤ p.h) : 24+24*p.jump ≤ p.h := by
  have a := Nat.le_trans (Nat.mul_le_mul_right (side p.h)
    (show 100000 ≤ rootFactor d by unfold rootFactor; omega)) (scaled_side large)
  have b := Nat.le_trans (enough d) large
  unfold Piece.jump Region.sepCost
  omega

theorem shrink (large : floorSize d ≤ p.h) (s : p.Split k) (b : Bool) :
    128*(speed (next k)*(s.piece b).h) ≤ 127*(speed k*p.h) := by
  have hm := s.monotone b
  cases k with
  | size =>
    have := small_jump large
    have := s.volume b
    simp only [speed,next]
    omega
  | marks | holes => simp only [speed,next]; omega

theorem decrease (large : floorSize d ≤ p.h) (s : p.Split k) (b : Bool) :
    fuel (s.piece b) (next k) < fuel p k := by
  have pos := Nat.le_trans (enough d) large
  have sp : 0 < speed k := by cases k <;> decide
  exact grade_less (Nat.ne_of_gt (Nat.mul_pos sp (by omega : 0 < p.h))) (shrink large s b)

end Planar.QPiece
