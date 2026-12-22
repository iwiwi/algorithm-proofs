module

public import RangeMode.LadderSize

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

namespace Stage

theorem u_count (s : Stage) : s.b*(s.e.t*s.base) = 8*(s.e.D*2^s.l) := by
  rw [base,Nat.pow_add,show (2:Nat)^4 = 8*2 by decide,← s.e.AD,← s.twice]
  ac_rfl

def shape (s : Stage) : Subset.Shape where
  t := s.e.t
  base := s.base
  a := s.a
  b := s.b
  A := s.e.A
  pad := s.d
  ht := s.e.tp
  hb := Nat.pow_pos (by decide)
  ha := Nat.pow_pos (by decide)
  slots := Nat.le_trans (Nat.le_mul_of_pos_right _ (zeta_pos _)) (Nat.le_of_eq s.at_eq)
  room := by rw [s.u_count]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ s.exp_le)

theorem block_size (s : Stage) : 4*(s.u*s.e.B) = s.e.A*s.a := by
  apply Nat.eq_of_mul_eq_mul_right (zeta_pos s.l)
  rw [Nat.mul_assoc s.e.A,s.at_eq,s.e.AD,← s.BX,← s.zu]; ac_rfl

theorem enough (s : Stage) : s.u*s.e.B+s.b*s.a ≤ s.e.A*s.a := by
  have := s.block_size
  have he : 2*(s.b*s.a) = s.e.A*s.a := by rw [← Nat.mul_assoc,s.twice]
  omega

theorem volume (s : Stage) : s.shape.U*s.F = 8*s.e.N := by
  change s.b*(s.e.t*s.base)*_ = _
  rw [s.u_count,← s.e.volume,← s.cap]; ac_rfl

theorem width (s : Stage) : s.e.D ≤ s.F := by
  unfold Scheme.D F h
  have := s.hl
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem chunk (s : Stage) : s.shape.n ≤ 16*s.e.t^2 := by
  change s.e.t * 2^(4+s.l) ≤ _
  rw [Nat.pow_add,show (2:Nat)^4=16 by decide,Nat.mul_left_comm,Nat.pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_trans s.exp_le s.XT))

theorem patterns (s : Stage) : s.shape.patterns ≤ s.e.Z^8 := by
  have hp := Nat.mul_le_mul_right s.a (pattern_slack s.l)
  rw [Nat.mul_assoc,Nat.mul_comm (zeta s.l),s.at_eq] at hp
  change 2^(2*s.e.t)*(2^(4+s.l))^s.a ≤ (2^s.e.t)^8
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_mul,Nat.add_comm 4]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem codes (s : Stage) : s.shape.C ≤ s.e.Q*s.e.Z^8 := by
  have hb : 0 < s.b := Nat.pow_pos (by decide)
  apply Nat.mul_le_mul _ s.patterns
  change s.b+1 ≤ s.e.Q
  have := s.e.AQ; have := s.twice; omega

theorem depth (s : Stage) : 2^(s.l/2) ≤ s.e.Z :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self _ _))
    (Nat.le_trans s.exp_le (Nat.le_trans s.XT s.e.tiny))

theorem path_volume (s : Stage) : s.F*(s.q/s.e.t)*2^(s.l/2) = 4*s.e.N := by
  rw [q,Nat.mul_div_cancel _ s.e.tp,← s.e.volume,← s.cap,← zeta_mul s.l]; ac_rfl

theorem list_volume (s : Stage) : s.q*s.e.A*2^(s.l/2) ≤ 4*s.e.N := by
  rw [q,← s.size]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.le_trans s.exp_le s.XT)))
  rw [← zeta_mul s.l,Nat.pow_two]
  conv => rhs; rhs; lhs; rhs; rw [← s.e.AD]
  exact Nat.le_of_eq (by ac_rfl)

end Stage

end RangeMode.Ladder
