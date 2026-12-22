module

public import RangeMode.SweepParams

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Params

def sim (s : Params) : Sim where
  l := s.L
  G := s.G
  t := s.t
  A := s.B*s.w^3
  ht := s.tp
  hl := by have := s.ample; have := s.tp; unfold addrBits L; omega
  hg := Nat.le_trans s.g_le s.QN

theorem dim (s : Params) : s.sim.D = s.d := by
  change s.B*s.w^3*s.t=s.B*s.t*s.w^3; ac_rfl

theorem framed (s : Params) :
    s.H.n = s.G*s.M ∧ s.H.w = s.G*s.M ∧ s.H.d = s.sim.D := by
  rw [s.GQ,s.dim,← s.d_eq]
  have h := s.c.summary s.q (s.b+s.r+3*s.v) 0
  exact ⟨h.1,h.2.1,h.2.2.1⟩

def frame (s : Params) : Frame where
  p := s.sim
  P := s.H
  M := s.M
  E := s.E
  groups := s.groups
  R := 2*s.M
  hm := Nat.pow_pos (by decide)
  he := Nat.pow_pos (by decide)
  hr := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  hn := s.framed.1
  hw := s.framed.2.1
  hd := s.framed.2.2
  split := s.partition.trans s.dim.symm

def core (s : Params) : Ref.Core := ⟨s.frame,s.dim.symm ▸ s.dp,s.gp⟩
def zone (s : Params) : Zone where
  a := s.core
  B := s.B
  s := s.w
  cap := s.t^16
  hp := s.wp
  bp := s.bp
  span := by
    change s.w^2*s.B ≤ s.sim.D
    rw [s.dim,d,Nat.mul_comm _ s.B]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ s.tp) (Nat.pow_le_pow_right s.wp (by decide))

def screen (s : Params) : Screen :=
  ⟨s.zone,s.r,Nat.le_trans (by decide) s.big,s.eq,s.w,s.wp,Nat.mul_le_mul s.wt s.wt,rfl,rfl,
    by change s.sim.D = s.B*s.t*(s.w^2*s.w); rw [← Nat.pow_succ]; exact s.dim,s.fit,s.reg⟩

def common (s : Params) : Common where
  s := s.screen
  dq := by change s.sim.D ≤ s.G*s.M; rw [s.dim,s.GQ]; exact s.dq
  maxN := by change s.G*s.M*s.B ≤ s.N; rw [s.GQ,s.QB]; exact Nat.le_refl _
  wide := Nat.le_refl _

theorem eq_q (s : Params) : s.common.Q = s.Q := s.GQ
theorem eq_d (s : Params) : s.common.p.d = s.d := s.dim
theorem covered (s : Params) : s.common.Q*s.common.B = s.Q*s.B := by
  rw [s.eq_q]; rfl

def pages (s : Params) := 2^(s.q+(s.b+s.r+3*s.v)-4*s.r)

theorem jumps (s : Params) : s.pages*s.t*s.t*s.t*s.t = s.d*s.Q := by
  have := s.ample; have := s.slack
  rw [pages,s.eq,← s.d_eq,Q,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  exact congrArg (fun n : Nat => 2^n) (by omega)

theorem pages_le (s : Params) : s.pages ≤ s.W := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos s.tp : 0 < s.t^4)
  have hh : s.t*s.w^3 ≤ s.t^4 :=
    Nat.le_trans (Nat.mul_le_mul_left s.t (Nat.pow_le_pow_left s.wt 3)) (Nat.le_of_eq Nat.pow_succ'.symm)
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ hh)
  rw [← s.area,Nat.pow_succ s.t 3,Nat.pow_succ s.t 2,Nat.pow_two,← Nat.mul_assoc,
    ← Nat.mul_assoc,← Nat.mul_assoc,s.jumps]
  exact Nat.mul_le_mul_right _ s.dq

end Params

end RangeMode.Sweep
