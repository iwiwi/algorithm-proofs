module

public import RangeMode.ThinnerParams

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Params

def sim (s : Params) : Sim where
  l := s.e.L
  G := s.G
  t := s.e.t
  A := 8*s.D
  ht := s.e.tp
  hl := s.e.sim.hl
  hg := Nat.le_trans s.g_le s.QN

theorem dim (s : Params) : s.sim.D = s.d := Nat.mul_assoc ..

theorem framed (s : Params) :
    s.H.n = s.G*s.e.M ∧ s.H.w = s.G*s.e.M ∧ s.H.d = s.sim.D := by
  rw [s.GQ,s.dim,← s.d_eq]
  have h := s.e.c.summary (s.e.d+s.e.r+s.e.r) (s.a+3+s.e.r) 0
  exact ⟨h.1,h.2.1,h.2.2.1⟩

def frame (s : Params) : Frame where
  p := s.sim
  P := s.H
  M := s.e.M
  E := s.E
  groups := s.groups
  R := 2*s.e.M
  hm := Nat.pow_pos (by decide)
  he := Nat.pow_pos (by decide)
  hr := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  hn := s.framed.1
  hw := s.framed.2.1
  hd := s.framed.2.2
  split := s.partition.trans s.dim.symm

def core (s : Params) : Ref.Core := ⟨s.frame,s.dim.symm ▸ s.dp,s.gp⟩
def common (s : Params) : Common where
  a := s.core
  B := s.B
  bp := s.bp
  dq := by change s.sim.D ≤ s.G*s.e.M; rw [s.dim,s.GQ]; exact s.dq
  maxN := by change s.G*s.e.M*s.B ≤ s.e.N; rw [s.GQ]; exact s.cap
  wide := Nat.le_refl _

theorem eq_q (s : Params) : s.common.Q = s.Q := s.GQ
theorem eq_d (s : Params) : s.common.p.d = s.d := s.dim
theorem covered (s : Params) : s.common.Q*s.common.B = s.Q*s.B := by
  rw [s.eq_q]; rfl

def stripe (s : Params) (l : Nat) : SparsePass.Band where
  a := s.core
  r := s.e.r
  l := min l s.e.r
  e := s.a-s.e.r
  large := s.big
  height := s.slack
  cap := Nat.min_le_right _ _
  radix := s.e.eq
  size := by
    change s.sim.D = 8*(s.B*s.e.t*s.e.t)
    rw [s.dim,s.Bt]; rfl
  reg := s.e.reg

def pages (s : Params) := 8*(s.Q*s.B)
theorem jumps (s : Params) :
    s.pages*s.common.a.b.p.t*s.common.a.b.p.t = s.common.p.d*s.common.Q := by
  rw [s.eq_d,s.eq_q]
  change 8*(s.Q*s.B)*s.e.t*s.e.t = 8*(s.D*s.e.t)*s.Q
  rw [← s.Bt]; ac_rfl

end Params

end RangeMode.Thinner
