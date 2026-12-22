module

public import RangeMode.BandParams

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Params

def sim (s : Params) : Sim where
  l := s.L
  G := s.G
  t := s.t
  A := s.B*(s.w*s.t^2)
  ht := s.tp
  hl := by have := s.ample; have := s.tp; unfold addrBits L; omega
  hg := Nat.le_trans s.g_le s.QN

theorem dim (s : Params) : s.sim.D = s.d := by
  change s.B*(s.w*s.t^2)*s.t=s.B*s.t*(s.w*s.t^2); ac_rfl

theorem framed (s : Params) :
    s.H.n = s.G*s.M ∧ s.H.w = s.G*s.M ∧ s.H.d = s.sim.D := by
  rw [s.GQ,s.dim,← s.d_eq]
  have h := s.c.summary s.q (s.b+s.r+(s.v+2*s.r)) 0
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
    rw [← s.dims]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ s.tp) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

def screen (s : Params) : Screen :=
  ⟨s.zone,s.r,Nat.le_trans (by decide) s.big,s.eq,s.tail,Nat.pow_pos (by decide),Nat.le_of_eq s.shape,rfl,rfl,
    by change s.sim.D=s.B*s.t*(s.w^2*s.tail); rw [s.dims]; exact s.dim,s.fit,s.reg⟩

def bins (a : Params) : Meet.Bundle where
  r := a.r
  large := a.big
  groups := 2^(a.b-a.r)
  B := a.B
  gp := Nat.pow_pos (by decide)
  count := by
    have := a.slack; have := a.ample
    change 2^(a.b-a.r)*2^a.r=2^a.b
    rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]

def slab (a : Params) := a.B*2^(a.r-a.v)

theorem pace (a : Params) : a.w*a.slab=a.B*a.t := by
  rw [slab,Nat.mul_left_comm,w,← Nat.pow_add,Nat.add_sub_of_le a.vr,a.eq]

theorem first (a : Params) : a.w^2*a.slab=a.B*a.t*a.w := by
  rw [Nat.pow_two,Nat.mul_assoc,a.pace,Nat.mul_comm]

def grid (s : Params) : Twin.Grid where
  s := s.screen
  bins := s.bins
  bucket := s.slab
  bp := Nat.mul_pos s.bp (Nat.pow_pos (by decide))
  eqt := s.eq.symm
  eqB := rfl
  zone := by
    change s.w^2*s.slab ≤ s.sim.D
    rw [s.dim,d,s.first]
    apply Nat.mul_le_mul_left
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos s.tp)

def common (s : Params) : Common where
  s := s.screen
  engine := s.grid.engine s.pace
  dq := by change s.sim.D ≤ s.G*s.M; rw [s.dim,s.GQ]; exact s.dq
  maxN := by change s.G*s.M*s.B ≤ s.N; rw [s.GQ,s.QB]; exact Nat.le_refl _
  wide := Nat.le_refl _

theorem eq_q (s : Params) : s.common.Q = s.Q := s.GQ
theorem eq_d (s : Params) : s.common.p.d = s.d := s.dim
theorem covered (s : Params) : s.common.Q*s.common.B = s.Q*s.B := by
  rw [s.eq_q]; rfl

def pages (s : Params) := 2^(s.q+(s.b+s.r+(s.v+2*s.r))-4*s.r)

theorem jumps (s : Params) : s.pages*s.t*s.t*s.t*s.t = s.d*s.Q := by
  have := s.ample; have := s.slack
  rw [pages,s.eq,← s.d_eq,Q,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  exact congrArg (fun n : Nat => 2^n) (by omega)

theorem pages_le (s : Params) : s.pages ≤ s.W := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos s.tp : 0 < s.t^4)
  have hh : s.t*(s.w*s.t^2) ≤ s.t^4 :=
    by
      rw [show s.t^4=s.t*(s.t*s.t^2) by rw [Nat.pow_succ' (n := 3),Nat.pow_succ' (n := 2)]]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ s.wt)
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ hh)
  rw [← s.area,Nat.pow_succ s.t 3,Nat.pow_succ s.t 2,Nat.pow_two,← Nat.mul_assoc,
    ← Nat.mul_assoc,← Nat.mul_assoc,s.jumps]
  exact Nat.mul_le_mul_right _ s.dq

end Params

end RangeMode.Band
