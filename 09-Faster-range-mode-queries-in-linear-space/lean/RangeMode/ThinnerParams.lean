module

public import RangeMode.ThinnerQuery

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

structure Params where
  e : Deep.Scheme
  full : e.u+e.v=e.r
  big : 6 ≤ e.r
  a : Nat
  inner : 1024*e.c.unit*e.t ≤ a
  order : a ≤ e.d

def useScale (s : Ladder.Scale) : Params := ⟨s.e,s.full,Nat.le_trans s.layers s.e.extra,s.e.d,s.e.large,Nat.le_refl _⟩

namespace Params

def Q (s : Params) := 2^(s.e.d+s.e.r+s.e.r)
def D (s : Params) := 2^s.a
def B (s : Params) := 2^(s.a-s.e.r)
def G (s : Params) := 2^(s.e.d+s.e.r+s.e.r-64*s.e.t)
def H (s : Params) := s.e.c.product (s.e.d+s.e.r+s.e.r) (s.a+3+s.e.r)
def d (s : Params) := 8*(s.D*s.e.t)
def groups (s : Params) := s.e.M^3
def E (s : Params) := 2^(s.a+3+s.e.r-64*s.e.t*3)

theorem qp (s : Params) : 0 < s.Q := Nat.pow_pos (by decide)
theorem bp (s : Params) : 0 < s.B := Nat.pow_pos (by decide)
theorem gp (s : Params) : 0 < s.G := Nat.pow_pos (by decide)
theorem dp (s : Params) : 0 < s.d := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) s.e.tp)

theorem ample (s : Params) : 1024*s.e.t ≤ s.a :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 1024 s.e.c.unit_pos)) s.inner

theorem Bt (s : Params) : s.B*s.e.t = s.D := by
  have := s.ample; have := s.e.small
  rw [B,s.e.eq,← Nat.pow_add,Nat.sub_add_cancel (by omega)]; rfl

theorem D_le (s : Params) : s.D ≤ s.e.D := Nat.pow_le_pow_right (by decide) s.order
theorem B_le (s : Params) : s.B ≤ s.e.A :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right s.order _)

theorem eqQ (s : Params) : s.Q = s.e.D*s.e.t*s.e.t := by
  rw [Q,Scheme.D,s.e.eq,Nat.pow_add,Nat.pow_add]

theorem eqN (s : Params) : s.e.D^2*s.e.t = s.e.N := by
  rw [Scheme.D,s.e.eq,← Nat.pow_mul,← Nat.pow_add,Scheme.N,Scheme.L,← s.full]
  exact congrArg (fun n : Nat => 2^n) (by omega)

theorem QB (s : Params) : s.Q*s.e.A = s.e.N := by
  rw [s.eqQ,← s.eqN,Nat.pow_two]
  conv => rhs; lhs; rhs; rw [← s.e.AD]
  ac_rfl

theorem cap (s : Params) : s.Q*s.B ≤ s.e.N :=
  Nat.le_trans (Nat.mul_le_mul_left _ s.B_le) (Nat.le_of_eq s.QB)

theorem rate (s : Params) : s.e.A^2*s.e.t^3 = s.e.N := by
  rw [Nat.pow_succ s.e.t 2,← Nat.mul_assoc,← Nat.mul_pow,s.e.AD,s.eqN]

theorem d_eq (s : Params) : 2^(s.a+3+s.e.r) = s.d := by
  rw [d,D,s.e.eq,Nat.pow_add,Nat.pow_add,show (2:Nat)^3=8 by decide]; ac_rfl

theorem dq (s : Params) : s.d ≤ s.Q := by
  rw [d,s.eqQ,Nat.mul_comm 8]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ s.D_le)
    (Nat.le_trans (by decide : 8 ≤ 32) s.e.ht)

theorem QN (s : Params) : s.Q ≤ s.e.N :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ s.bp) s.cap
theorem GQ (s : Params) : s.G*s.e.M = s.Q := by
  have := s.e.ample
  rw [G,Scheme.M,Q,← Nat.pow_add,Nat.sub_add_cancel (by omega)]

theorem g_le (s : Params) : s.G ≤ s.Q :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) (Nat.le_of_eq s.GQ)

theorem partition (s : Params) : s.groups*s.E = s.d := by
  have := s.ample
  rw [groups,Scheme.M,E,← Nat.pow_mul,← Nat.pow_add,Nat.add_sub_of_le (by omega),s.d_eq]

theorem area (s : Params) : s.Q*s.Q = s.e.N*s.e.t^3 := by
  rw [s.eqQ,← s.eqN,Nat.pow_succ s.e.t 2,Nat.pow_two,Nat.pow_two]; ac_rfl

theorem slack (s : Params) : s.e.r+1 ≤ s.a-s.e.r := by
  have := s.ample; have := s.e.small; omega

set_option exponentiation.threshold 1024 in
theorem strong (s : Params) : s.e.Z^512 ≤ s.B := by
  have := s.ample; have := s.e.small
  unfold Scheme.Z B
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tB (s : Params) : s.e.t ≤ s.B := by
  have := s.slack
  rw [s.e.eq]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem BQ (s : Params) : s.B ≤ s.Q :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ s.e.tp) (Nat.le_trans (Nat.le_of_eq s.Bt)
    (Nat.le_trans s.D_le (Nat.le_trans (Nat.le_mul_of_pos_right _ s.e.tp)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ s.e.tp) (Nat.le_of_eq s.eqQ.symm)))))

end Params

end RangeMode.Thinner
