module

public import RangeMode.BandSteps

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Params
set_option exponentiation.threshold 1024

theorem zB (a : Params) : a.Z ≤ a.B :=
  Nat.le_trans (by simpa using a.power (by decide : 1 ≤ 1024)) a.strong
theorem binsZ (a : Params) : a.bins.Z = a.Z := by
  change 2^(2^a.r)=2^a.t; rw [a.eq]
theorem count (a : Params) : a.common.Q*a.G*(1+3*a.bins.groups) < 2^(4*a.L) := by
  have hx : 16 ≤ a.N := Nat.le_trans a.wide (Nat.le_trans a.zB (Nat.le_trans a.BQ a.QN))
  have hv : a.bins.groups ≤ a.N := Nat.le_trans a.bins.count_le (Nat.le_trans a.BQ a.QN)
  have hl : 1+3*a.bins.groups < a.N*a.N := by
    have := Nat.mul_le_mul_right a.N hx; omega
  rw [a.eq_q,Nat.mul_comm 4,Nat.pow_mul,show (4:Nat)=2+2 by decide,Nat.pow_add,Nat.pow_two]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul a.QN (Nat.le_trans a.g_le a.QN))
    hl (Nat.mul_pos (by omega : 0 < a.N) (by omega : 0 < a.N))

theorem capacityAF (a : Params) : 4*a.L*(4*(a.bins.Z^4+1)) ≤ a.B := by
  have hb : 4 ≤ a.Z := Nat.le_trans (by decide) a.wide
  have hc : a.Z^4+1 ≤ a.Z^5 := by
    have := Nat.pow_pos a.zp (n := 4)
    have := Nat.mul_le_mul_right (a.Z^4) hb
    rw [Nat.pow_succ' (n:=4)]; omega
  rw [a.binsZ]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul hb (show a.L ≤ a.Z from a.scope))
    (Nat.mul_le_mul hb hc))
  rw [← Nat.pow_two,← Nat.pow_succ',← Nat.pow_add]
  exact Nat.le_trans (a.power (by decide)) a.strong

def blockWidth (a : Params) (i : Nat) := 8*(2^(2*i)*a.slab)

theorem zones (a : Params) {i : Nat} (hi : i ≤ a.u) :
    a.w^2*a.blockWidth i ≤ a.sim.D := by
  have := a.distance
  have hh : 8*2^(2*i) ≤ a.t^2 := by
    rw [show (8:Nat)=2^3 by decide,← Nat.pow_add,a.eq,← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [a.dim,d,blockWidth]
  calc
    _ = a.w^2*a.slab*(8*2^(2*i)) := by ac_rfl
    _ ≤ _ := by rw [a.first,← Nat.mul_assoc (a.B*a.t) a.w]; exact Nat.mul_le_mul_left _ hh

def strip (a : Params) (i : Nat) (hi : i < a.u) : Strip a.common where
  p := a.span i (Nat.le_of_lt hi)
  eqB := rfl
  eqQ := a.eq_q.symm
  bins := a.bins
  eqt := a.eq.symm
  eqB' := rfl
  bucket := a.blockWidth i
  bp := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.mul_pos a.bp (Nat.pow_pos (by decide))))
  zone := a.zones (Nat.le_of_lt hi)
  d := 2*i
  hd := by change 2*i ≤ a.r; have := a.distance; omega
  pace := by
    change a.stride i*zeta (2*i)=a.t
    rw [zeta,show Ladder.half (2*i)=i by unfold Ladder.half; omega]
    exact a.shrink (Nat.le_of_lt hi)
  step := by
    change a.w*(8*(2^(2*i)*a.slab)) = 8*(2^(2*i)*(a.B*a.t))
    rw [Nat.mul_left_comm,Nat.mul_left_comm a.w,a.pace]
  divides := by
    change 2^(a.r-i) ∣ 2^(64*a.t)
    apply Nat.pow_dvd_pow; have := a.slack; omega
  room := a.count
  big := a.capacityAF

end Params

end RangeMode.Band
