module

public import RangeMode.ThinnerLayout

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

structure Row extends Params where
  l : Nat
  hl : l ≤ e.r

namespace Row

def y (s : Row) := s.e.r - 2 - Ladder.half s.l
def u (s : Row) := 2^s.y
def q (s : Row) := 4*(zeta s.l*s.e.D)*s.e.t
def h (s : Row) := s.e.d+s.e.r-s.l
def F (s : Row) := 2^s.h
def band (s : Row) := s.stripe s.l

theorem depths (s : Row) : 2+Ladder.half s.l ≤ s.e.r := by
  have := s.hl; have := s.big; unfold Ladder.half; omega

theorem zu (s : Row) : 4*zeta s.l*s.u = s.e.t := by
  have := s.depths
  rw [show (4:Nat)=2^2 by decide,zeta,u,← Nat.pow_add,← Nat.pow_add,y,s.e.eq,
    show 2+Ladder.half s.l+(s.e.r-2-Ladder.half s.l)=s.e.r by omega]

theorem zp (s : Row) : 0 < s.u := Nat.pow_pos (by decide)

theorem qu (s : Row) : s.q*s.u = s.Q := by
  rw [q,s.eqQ,← s.zu]; ac_rfl

theorem cap (s : Row) : s.F*2^s.l = s.e.D*s.e.t := by
  have := s.hl
  rw [F,h,← Nat.pow_add,Nat.sub_add_cancel (by omega),s.e.eq,Nat.pow_add]; rfl

theorem exp_le (s : Row) : 2^s.l ≤ s.e.t := by
  rw [s.e.eq]; exact Nat.pow_le_pow_right (by decide) s.hl

theorem width (s : Row) : s.e.D ≤ s.F := by
  unfold Scheme.D F h
  have := s.hl
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem depth (s : Row) : 2^(s.l/2) ≤ s.e.Z :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self _ _))
    (Nat.le_trans s.exp_le s.e.tiny)

theorem D_eq (s : Row) : s.band.D = s.D := s.Bt
theorem l_eq (s : Row) : s.band.l = s.l := Nat.min_eq_left s.hl
theorem U_eq (s : Row) : s.band.U = 8*(s.D*2^s.l) := by
  rw [SparsePass.Band.U,s.D_eq,s.l_eq]

theorem volume (s : Row) : s.band.U*s.F = 8*(s.Q*s.B) := by
  rw [s.U_eq,s.eqQ,← s.Bt,show s.e.D*s.e.t*s.e.t=(s.e.D*s.e.t)*s.e.t from rfl,
    ← s.cap]; ac_rfl

theorem path_volume (s : Row) : s.F*(s.q/s.e.t)*2^(s.l/2) = 4*s.e.N := by
  rw [q,Nat.mul_div_cancel _ s.e.tp,← s.eqN,Nat.pow_two,Nat.mul_assoc s.e.D,← s.cap,← zeta_mul s.l]
  ac_rfl

theorem list_volume (s : Row) : s.q*s.B*2^(s.l/2) ≤ 4*s.e.N := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s.B_le))
  rw [q,← s.eqN]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ s.exp_le))
  rw [← zeta_mul s.l,Nat.pow_two]
  conv => rhs; rhs; lhs; rhs; rw [← s.e.AD]
  exact Nat.le_of_eq (by ac_rfl)

end Row

end RangeMode.Thinner
