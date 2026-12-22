module

public import RangeMode.WidePlan

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Wide

theorem framed (u : Wide) : u.P.n = u.b.e.G*u.b.e.M ∧ u.P.w = u.b.e.G*u.b.e.M ∧
    u.P.d = u.A*u.b.e.t := by
  rw [u.b.e.GM,u.AD]
  have h := u.b.e.c.summary (u.b.e.d+u.b.e.v+u.b.e.r) u.a 0
  exact ⟨h.1,h.2.1,h.2.2.1⟩

def sim (u : Wide) : Sim := {u.b.e.sim with A := u.A}

def frame (u : Wide) : Frame where
  p := u.sim
  P := u.P
  M := u.b.e.M
  E := u.E
  groups := u.b.e.Z
  R := 2*u.b.e.M
  hm := Nat.pow_pos (by decide)
  he := Nat.pow_pos (by decide)
  hr := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  hn := u.framed.1
  hw := u.framed.2.1
  hd := u.framed.2.2
  split := u.ZE.trans u.AD.symm

theorem frame_Q (u : Wide) : u.frame.Q = u.b.e.Q := u.b.e.GM
theorem frame_D (u : Wide) : u.frame.p.D = u.D := u.AD

def config (u : Wide) : Config where
  frame := u.frame
  B := u.B
  F := u.b.e.F
  a := u.b.e.d+u.b.e.u+u.b.e.v
  b := u.a+u.b.e.u-u.b.e.r
  f_pow := rfl
  b_pow := rfl
  cover := by rw [u.frame_Q,u.frame_D,u.cover]
  scope := by
    rw [u.frame_Q]
    exact Nat.le_trans (Nat.mul_le_mul_left _ u.bl) (Nat.le_of_eq u.b.e.cover)
  wide := Nat.le_refl _
  tabs := u.b.e.config.tabs
  enabled := ⟨⟨u.b.e.r,u.b.e.eq⟩,u.b.e.reg,by rw [u.frame_D]; exact u.dp⟩
  room := u.room

def s (u : Wide) : Spec := {u.b.s with B := u.B, hb := u.bp}
def grid (u : Wide) : Grid := {u.b.p with s := u.s, Y := u.Y, pos := u.yp}

theorem reserved (u : Wide) : u.grid.reserve = u.b.e.N := by
  change u.b.p.Q*(u.B*u.Y) = _
  rw [u.b.Q_eq,u.BY,u.b.e.cover]

theorem funded (u : Wide) : u.grid.Funded := by
  refine ⟨u.b.mask,?_,?_,?_,u.room⟩
  · change u.b.p.Q*u.b.s.credit ≤ u.B*u.Y*u.b.s.R
    rw [u.BY]; exact u.b.enough
  · have h := u.b.fit
    rw [u.b.total_eq] at h
    rw [u.reserved]
    apply Nat.le_trans _ h
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ u.bl) _) _) _
  · change u.grid.reserve.log2+1 ≤ u.B
    rw [u.reserved,Deep.Scheme.N,Nat.log2_two_pow]
    have := u.headroom; omega

theorem joint (u : Wide) : u.grid.Joint u.config :=
  ⟨u.funded,rfl,rfl,u.b.Q_eq.trans u.frame_Q.symm⟩

theorem low (u : Wide) : u.grid.size ≤ 30*u.b.e.N := by
  have hh : u.grid.dirSpace = u.b.p.dirSpace := by
    rw [Grid.dirSpace,Grid.block,u.reserved,Grid.dirSpace,Grid.block,u.b.total_eq]
  apply Nat.le_trans _ u.b.low
  rw [Grid.size,hh,Grid.size]
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ u.bl)
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add u.bl (Nat.add_le_add u.bl u.bl))

end Wide

end RangeMode.Cross
