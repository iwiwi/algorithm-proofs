module

public import RangeMode.DeepChoose

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

set_option exponentiation.threshold 1024

namespace Scheme

def L (e : Scheme) := 2*e.d+e.u+e.v
def X (e : Scheme) := 2^e.v
def D (e : Scheme) := 2^e.d
def N (e : Scheme) := 2^e.L
def S (e : Scheme) := 2^e.u
def Z (e : Scheme) := 2^e.t
def Q (e : Scheme) := 2^(e.d+e.v+e.r)
def A (e : Scheme) := 2^(e.d-e.r)
def B (e : Scheme) := 2^(e.d+e.u-e.r)
def F (e : Scheme) := 2^(e.d+e.u+e.v)
def G (e : Scheme) := 2^(e.d+e.v+e.r-64*e.t)
def M (e : Scheme) := 2^(64*e.t)
def E (e : Scheme) := 2^(e.d-e.t)
def P (e : Scheme) := e.c.product (e.d+e.v+e.r) e.d

theorem ample (e : Scheme) : 1024*e.t ≤ e.d :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 1024 e.c.unit_pos)) e.large

theorem small (e : Scheme) : e.r < e.t ∧ e.u < e.t :=
  ⟨Nat.lt_of_lt_of_eq Nat.lt_two_pow_self e.eq.symm,Nat.lt_of_lt_of_le Nat.lt_two_pow_self e.slow⟩

theorem tiny (e : Scheme) : e.t ≤ e.Z := Nat.le_of_lt Nat.lt_two_pow_self

theorem wide (e : Scheme) : 16 ≤ e.Z := by have := e.ht; have := e.tiny; omega

theorem dp (e : Scheme) : 0 < e.D := Nat.pow_pos (by decide)
theorem tp (e : Scheme) : 0 < e.t := by have := e.ht; omega
theorem sp (e : Scheme) : 0 < e.S := Nat.pow_pos (by decide)
theorem bp (e : Scheme) : 0 < e.B := Nat.pow_pos (by decide)

theorem Dlarge (e : Scheme) : e.Z^1024 ≤ e.D := by
  rw [D,Z,← Nat.pow_mul,Nat.mul_comm e.t]
  exact Nat.pow_le_pow_right (by decide) e.ample

theorem d_large {e : Scheme} {k : Nat} (hk : k ≤ 1024) : e.Z^k ≤ e.D :=
  Nat.le_trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2)) hk) e.Dlarge

theorem DN (e : Scheme) : e.D ≤ e.N := by
  unfold D N L; exact Nat.pow_le_pow_right (by decide) (by omega)
theorem DQ (e : Scheme) : e.D ≤ e.Q := by
  unfold D Q; exact Nat.pow_le_pow_right (by decide) (by omega)
theorem QN (e : Scheme) : e.Q ≤ e.N := by
  have := e.ample; have := e.small
  unfold Q N L; exact Nat.pow_le_pow_right (by decide) (by omega)
theorem Q_eq (e : Scheme) : e.Q = e.D*e.X*e.t := by rw [Q,D,X,e.eq,Nat.pow_add,Nat.pow_add]
theorem M_eq (e : Scheme) : e.M = e.Z^64 := by rw [M,Z,← Nat.pow_mul,Nat.mul_comm e.t]
theorem F_eq (e : Scheme) : e.F = e.D*e.S*e.X := by rw [F,D,S,X,Nat.pow_add,Nat.pow_add]
theorem GM (e : Scheme) : e.G*e.M = e.Q := by
  have := e.ample
  rw [G,M,Q,← Nat.pow_add,Nat.sub_add_cancel (by omega)]
theorem GQ (e : Scheme) : e.G ≤ e.Q :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) (Nat.le_of_eq e.GM)

theorem AD (e : Scheme) : e.A*e.t = e.D := by
  have := e.ample; have := e.small
  rw [A,D,e.eq,← Nat.pow_add,Nat.sub_add_cancel (by omega)]
theorem ZE (e : Scheme) : e.Z*e.E = e.D := by
  have := e.ample
  rw [E,Z,D,← Nat.pow_add,Nat.add_sub_of_le (by omega)]
theorem AS (e : Scheme) : e.A*e.S = e.B := by
  have := e.ample; have := e.small
  rw [B,A,S,← Nat.pow_add,show e.d-e.r+e.u=e.d+e.u-e.r by omega]
theorem Bt (e : Scheme) : e.B*e.t = e.D*e.S := by
  rw [← e.AS,Nat.mul_right_comm,e.AD]
theorem cover (e : Scheme) : e.Q*e.B = e.N := by
  have := e.ample; have := e.small
  rw [Q,B,N,L,← Nat.pow_add,show e.d+e.v+e.r+(e.d+e.u-e.r)=2*e.d+e.u+e.v by omega]
theorem volume (e : Scheme) : e.D*e.F = e.N := by
  rw [D,F,N,L,← Nat.pow_add,show e.d+(e.d+e.u+e.v)=2*e.d+e.u+e.v by omega]

theorem Bwide (e : Scheme) : e.Z^512 ≤ e.B := by
  have := e.ample; have := e.small
  rw [Z,B,← Nat.pow_mul,Nat.mul_comm e.t]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem room (e : Scheme) : 2*(e.d+e.u+e.v)+1 ≤ e.B := by
  have h : e.L ≤ e.Z := e.scope
  have := e.wide
  have hh : 3*e.Z ≤ e.Z^512 := Nat.le_trans
    (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega) : 3*e.Z ≤ e.Z^2)
    (Nat.pow_le_pow_right (by omega) (by decide))
  have := e.Bwide; unfold L at h; omega

theorem framed (e : Scheme) : e.P.n = e.G*e.M ∧ e.P.w = e.G*e.M ∧ e.P.d = e.A*e.t := by
  rw [e.GM,e.AD]
  have h := e.c.summary (e.d+e.v+e.r) e.d 0
  exact ⟨h.1,h.2.1,h.2.2.1⟩

def sim (e : Scheme) : Sim where
  l := e.L
  G := e.G
  t := e.t
  A := e.A
  ht := e.tp
  hl := by have := e.ht; have := e.ample; unfold addrBits L; omega
  hg := Nat.le_trans e.GQ e.QN

def frame (e : Scheme) : Frame where
  p := e.sim
  P := e.P
  M := e.M
  E := e.E
  groups := e.Z
  R := 2*e.M
  hm := Nat.pow_pos (by decide)
  he := Nat.pow_pos (by decide)
  hr := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  hn := e.framed.1
  hw := e.framed.2.1
  hd := e.framed.2.2
  split := e.ZE.trans e.AD.symm

theorem frame_Q (e : Scheme) : e.frame.Q = e.Q := e.GM
theorem frame_D (e : Scheme) : e.frame.p.D = e.D := e.AD

def config (e : Scheme) : Config where
  frame := e.frame
  B := e.B
  F := e.F
  a := e.d+e.u+e.v
  b := e.d+e.u-e.r
  f_pow := rfl
  b_pow := rfl
  cover := by rw [e.frame_Q,e.frame_D,e.cover,e.volume]
  scope := by rw [e.frame_Q,e.cover]; exact Nat.le_refl _
  wide := Nat.le_refl _
  tabs := ⟨e.D*e.X,by rw [e.frame_Q,e.Q_eq,Nat.mul_comm]; rfl⟩
  enabled := ⟨⟨e.r,e.eq⟩,e.reg,by rw [e.frame_D]; exact e.dp⟩
  room := e.room

theorem allocated (e : Scheme) : e.config.Q*e.config.B = e.N := by
  change e.frame.Q*e.B = e.N
  rw [e.frame_Q,e.cover]

end Scheme

end RangeMode.Deep
