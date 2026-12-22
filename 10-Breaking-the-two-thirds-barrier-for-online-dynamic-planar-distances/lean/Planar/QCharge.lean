module
public import Planar.QDepth

@[expose] public section

/-! The threshold includes one global logarithmic factor squared.
    It bounds the total marginal cost of all duplicated boundaries
    by a constant fraction of the initial volume. -/
namespace Planar.QPiece
open Planar.QCircuit.Layout

variable {p : Piece} {k : Phase} {n m d t : Nat}

noncomputable def mass (t : Nat) (p : Piece) := p.h + t*p.marks

theorem threshold (no : ¬fits p d t) : area d t ≤ mass t p := by
  unfold mass
  by_cases low : p.h ≤ area d t
  · have v : perimeter d t ≤ p.marks :=
      Nat.le_of_lt (Nat.lt_of_not_le (fun e => no ⟨low,e⟩))
    have h := Nat.mul_le_mul_left t v
    rw [perimeter,Nat.mul_left_comm] at h
    exact Nat.le_trans h (Nat.le_add_left _ _)
  · omega

theorem area_fact (d t) :
    (rootFactor d*t)*(rootFactor d*t) = area d t :=
  Nat.mul_mul_mul_comm _ _ _ _

theorem pay (pos : 0 < t) (no : ¬fits p d t) :
    rootFactor d*t*side p.h ≤ 2*mass t p := by
  have large := volume_large pos no
  have left : p.h ≤ mass t p := Nat.le_add_right _ _
  have a := (side_bounds p.h).2.2
  rw [Nat.max_eq_right (by omega : 1 ≤ p.h)] at a
  apply Nat.mul_self_le_mul_self_iff.mp
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 2,area_fact]
  have q := Nat.mul_le_mul (threshold no) (Nat.le_trans a (Nat.mul_le_mul_left 4 left))
  rw [Nat.mul_left_comm (mass t p) 4] at q
  exact q

theorem budget (pos : 0 < t) (no : ¬fits p d t) (s : p.Split k) :
    2*d*(mass t (s.piece false)+mass t (s.piece true)) ≤
      (2*d+1)*mass t p := by
  have charge := pay pos no
  have a := s.total_size
  have b := Nat.mul_le_mul_left t s.total_marks
  rw [Nat.mul_add,Nat.mul_add] at b
  have y : mass t (s.piece false)+mass t (s.piece true) ≤
      mass t p + 4*t*p.jump := by
    have g := Nat.le_mul_of_pos_left p.jump pos
    rw [Nat.mul_left_comm t 2] at b
    unfold mass
    rw [Nat.mul_assoc]
    omega
  have hit := Nat.mul_le_mul_left (2*d) y
  have lim : 2*d*(4*t*p.jump) ≤ mass t p := by
    have hs := (side_bounds p.h).1
    have small : p.jump ≤ 42 * side p.h := by unfold Piece.jump Region.sepCost; omega
    have le := Nat.mul_le_mul_left (2*d*4*t) small
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    refine Nat.le_trans le ?_
    have q : 2*(2*d*4*t*(42*side p.h)) ≤ rootFactor d*t*side p.h := by
      have coef : 2*(2*d*4*t*42) ≤ rootFactor d*t := by
        rw [show 2*(2*d*4*t*42) = 672*d*t by rw [show 672 = 2*2*4*42 by decide]; ac_rfl]
        exact Nat.mul_le_mul_right _ (show 672*d ≤ rootFactor d by unfold rootFactor; omega)
      have t := Nat.mul_le_mul_right (side p.h) coef
      rw [←Nat.mul_assoc,←Nat.mul_assoc]
      simpa only [Nat.mul_assoc] using t
    omega
  rw [Nat.mul_add (2*d) (mass t p)] at hit
  rw [Nat.add_mul,Nat.one_mul]
  omega

end Planar.QPiece
