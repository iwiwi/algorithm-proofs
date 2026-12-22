module

public import RangeMode.BandQuery

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

structure Params where
  c : Bulk.Core
  q : Nat
  b : Nat
  r : Nat
  v : Nat
  t : Nat
  big : 8 ≤ r
  eq : t = 2^r
  ord : b+r+(v+2*r) ≤ q
  fit : r*2^v ≤ t
  inner : 1024*c.unit*t ≤ b
  scope : q+b ≤ 2^t
  narrow : 8*(r-v)+4 ≤ r
  reg : Register (q+b) t

namespace Params
set_option exponentiation.threshold 1024

def L (a : Params) := a.q+a.b
def Q (a : Params) := 2^a.q
def B (a : Params) := 2^a.b
def N (a : Params) := 2^a.L
def w (a : Params) := 2^a.v
def u (a : Params) := a.r-a.v
def tail (a : Params) := 2^(2*a.r-a.v)
def V (a : Params) := 2^(a.q-a.r-(a.v+2*a.r))
def W (a : Params) := a.Q*a.V
def Z (a : Params) := 2^a.t
def M (a : Params) := 2^(64*a.t)
def G (a : Params) := 2^(a.q-64*a.t)
def H (a : Params) := a.c.product a.q (a.b+a.r+(a.v+2*a.r))
def groups (a : Params) := a.M^3
def E (a : Params) := 2^(a.b+a.r+(a.v+2*a.r)-64*a.t*3)
def d (a : Params) := a.B*a.t*(a.w*a.t^2)

theorem tp (a : Params) : 0 < a.t := by rw [a.eq]; exact Nat.pow_pos (by decide)
theorem bp (a : Params) : 0 < a.B := Nat.pow_pos (by decide)
theorem wp (a : Params) : 0 < a.w := Nat.pow_pos (by decide)
theorem zp (a : Params) : 0 < a.Z := Nat.pow_pos (by decide)
theorem gp (a : Params) : 0 < a.G := Nat.pow_pos (by decide)
theorem dp (a : Params) : 0 < a.d := Nat.mul_pos (Nat.mul_pos a.bp a.tp) (Nat.mul_pos a.wp (Nat.pow_pos a.tp))
theorem qp (a : Params) : 0 < a.Q := Nat.pow_pos (by decide)

theorem shape (a : Params) : a.w*a.tail = a.t*a.t := by
  have := a.ord; have := a.fit
  have hm : a.v ≤ a.r := by
    have hl := Nat.le_trans (Nat.le_mul_of_pos_left (2^a.v) (show 0 < a.r by have := a.big; omega)) a.fit
    rw [a.eq] at hl
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hl
  rw [w,tail,a.eq,← Nat.pow_add,← Nat.pow_add]; congr 1; omega

theorem dims (a : Params) : a.w^2*a.tail = a.w*a.t^2 := by
  rw [Nat.pow_two,Nat.mul_assoc,a.shape,Nat.pow_two]

theorem ample (a : Params) : 1024*a.t ≤ a.b :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 1024 a.c.unit_pos)) a.inner

theorem capacity (a : Params) : a.r*a.w ≤ a.t := a.fit
theorem wt (a : Params) : a.w ≤ a.t :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (by have := a.big; omega)) a.capacity
theorem vr (a : Params) : a.v ≤ a.r :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (a.eq ▸ a.wt : a.w ≤ 2^a.r)

theorem slack (a : Params) : 4*a.r+4 ≤ a.t := by rw [a.eq]; exact width_slack (by have := a.big; omega)
theorem tiny (a : Params) : a.t ≤ a.Z := Nat.le_of_lt Nat.lt_two_pow_self
theorem wide (a : Params) : 16 ≤ a.Z := by have := a.big; have := a.slack; have := a.tiny; omega
theorem power (a : Params) {i j : Nat} (h : i ≤ j) : a.Z^i ≤ a.Z^j := Nat.pow_le_pow_right a.zp h
theorem strong (a : Params) : a.Z^1024 ≤ a.B := by
  unfold Z B
  rw [← Nat.pow_mul,Nat.mul_comm]; exact Nat.pow_le_pow_right (by decide) a.ample

theorem M_eq (a : Params) : a.M = a.Z^64 := by rw [M,Z,Nat.mul_comm,Nat.pow_mul]
theorem GQ (a : Params) : a.G*a.M = a.Q := by
  have := a.ord; have := a.ample
  rw [G,M,Q,← Nat.pow_add,Nat.sub_add_cancel (by omega)]
theorem g_le (a : Params) : a.G ≤ a.Q :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) (Nat.le_of_eq a.GQ)
theorem d_eq (a : Params) : 2^(a.b+a.r+(a.v+2*a.r)) = a.d := by
  rw [d,B,a.eq,w,← Nat.pow_mul,Nat.mul_comm a.r 2,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
theorem partition (a : Params) : a.groups*a.E = a.d := by
  have := a.ample
  rw [groups,M,E,← Nat.pow_mul,← Nat.pow_add,Nat.add_sub_of_le (by omega),a.d_eq]

theorem eqQ (a : Params) : a.V*a.t*(a.w*a.t^2) = a.Q := by
  have := a.ord
  rw [V,a.eq,w,Q,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  exact congrArg (fun n : Nat => 2^n) (by omega)
theorem QB (a : Params) : a.Q*a.B = a.N := (Nat.pow_add ..).symm
theorem QN (a : Params) : a.Q ≤ a.N :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ a.bp) (Nat.le_of_eq a.QB)
theorem BV (a : Params) : a.B ≤ a.V :=
  Nat.pow_le_pow_right (by decide) (by have := a.ord; omega)
theorem NW (a : Params) : a.N ≤ a.W := by rw [← a.QB]; exact Nat.mul_le_mul_left _ a.BV
theorem QW (a : Params) : a.Q ≤ a.W := Nat.le_trans a.QN a.NW
theorem dq (a : Params) : a.d ≤ a.Q := by rw [← a.d_eq]; exact Nat.pow_le_pow_right (by decide) a.ord
theorem BQ (a : Params) : a.B ≤ a.Q := Nat.pow_le_pow_right (by decide) (by have := a.ord; omega)
theorem area (a : Params) : a.Q*a.Q = a.W*(a.t*(a.w*a.t^2)) := by
  rw [W,← Nat.mul_assoc,Nat.mul_assoc a.Q,Nat.mul_assoc a.Q,a.eqQ]
theorem v_d (a : Params) : a.d*a.V = a.Q*a.B := by rw [d,← a.eqQ]; ac_rfl

end Params

end RangeMode.Band
