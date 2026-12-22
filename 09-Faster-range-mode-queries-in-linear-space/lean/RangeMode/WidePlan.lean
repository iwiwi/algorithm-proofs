module

public import RangeMode.CrossBuilder

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

/-- Change the stride and the number of high coordinates simultaneously.
The number of possible cuts and both search thresholds stay fixed. -/
structure Wide where
  b : Shape
  a : Nat
  y : Nat
  split : a+y = b.e.d
  big : 1024*b.e.c.unit*b.e.t ≤ a

set_option exponentiation.threshold 1024

namespace Wide

def Y (u : Wide) := 2^u.y
def D (u : Wide) := 2^u.a
def A (u : Wide) := 2^(u.a-u.b.e.r)
def B (u : Wide) := 2^(u.a+u.b.e.u-u.b.e.r)
def E (u : Wide) := 2^(u.a-u.b.e.t)
def P (u : Wide) := u.b.e.c.product (u.b.e.d+u.b.e.v+u.b.e.r) u.a

theorem yp (u : Wide) : 0 < u.Y := Nat.pow_pos (by decide)
theorem dp (u : Wide) : 0 < u.D := Nat.pow_pos (by decide)
theorem bp (u : Wide) : 0 < u.B := Nat.pow_pos (by decide)

theorem ample (u : Wide) : 1024*u.b.e.t ≤ u.a :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 1024 u.b.e.c.unit_pos)) u.big

theorem exp (u : Wide) : u.a ≤ u.b.e.d := by have := u.split; omega
theorem DY (u : Wide) : u.D*u.Y = u.b.e.D := by rw [D,Y,← Nat.pow_add,u.split]; rfl
theorem BY (u : Wide) : u.B*u.Y = u.b.e.B := by
  have := u.ample; have := u.b.e.small; have := u.split
  rw [B,Y,← Nat.pow_add,Deep.Scheme.B]; congr 1; omega

theorem AD (u : Wide) : u.A*u.b.e.t = u.D := by
  have := u.ample; have := u.b.e.small
  rw [A,D,u.b.e.eq,← Nat.pow_add,Nat.sub_add_cancel (by omega)]
theorem ZE (u : Wide) : u.b.e.Z*u.E = u.D := by
  rw [E,D,Deep.Scheme.Z,← Nat.pow_add,Nat.add_sub_of_le (by have := u.ample; omega)]
theorem AS (u : Wide) : u.A*u.b.e.S = u.B := by
  have := u.ample; have := u.b.e.small
  rw [A,Deep.Scheme.S,← Nat.pow_add,B]; congr 1; omega
theorem Bt (u : Wide) : u.B*u.b.e.t = u.D*u.b.e.S := by
  rw [← u.AS,Nat.mul_right_comm,u.AD]

theorem dl (u : Wide) : u.D ≤ u.b.e.D :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ u.yp) (Nat.le_of_eq u.DY)
theorem al (u : Wide) : u.A ≤ u.b.e.A :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right u.exp _)
theorem bl (u : Wide) : u.B ≤ u.b.e.B :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ u.yp) (Nat.le_of_eq u.BY)

theorem Bwide (u : Wide) : u.b.e.Z^512 ≤ u.B := by
  have := u.ample; have := u.b.e.small
  rw [Deep.Scheme.Z,B,← Nat.pow_mul,Nat.mul_comm u.b.e.t]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem headroom (u : Wide) : 2*u.b.e.L+1 ≤ u.B := by
  have h : u.b.e.L ≤ u.b.e.Z := u.b.e.scope
  have := u.b.e.wide
  have hh : 3*u.b.e.Z ≤ u.b.e.Z^512 := Nat.le_trans
    (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega) : 3*u.b.e.Z ≤ u.b.e.Z^2)
    (Nat.pow_le_pow_right (by omega) (by decide))
  have := u.Bwide; omega

theorem room (u : Wide) : 2*(u.b.e.d+u.b.e.u+u.b.e.v)+1 ≤ u.B := by
  have := u.headroom; unfold Deep.Scheme.L at *; omega

theorem volume (u : Wide) : u.b.e.Q*u.B*u.Y = u.b.e.N := by
  rw [Nat.mul_assoc,u.BY,u.b.e.cover]

theorem cover (u : Wide) : u.b.e.Q*u.B = u.D*u.b.e.F := by
  apply Nat.eq_of_mul_eq_mul_right u.yp
  rw [u.volume,Nat.mul_right_comm u.D,u.DY,u.b.e.volume]

theorem chunk (u : Wide) : u.E ≤ u.B := by
  have hx : u.D ≤ u.B*u.b.e.t := by rw [u.Bt]; exact Nat.le_mul_of_pos_right _ u.b.e.sp
  apply Nat.le_of_mul_le_mul_left _ u.b.e.zp
  rw [u.ZE,Nat.mul_comm]
  exact Nat.le_trans hx (Nat.mul_le_mul_left _ u.b.e.tiny)

end Wide

end RangeMode.Cross
