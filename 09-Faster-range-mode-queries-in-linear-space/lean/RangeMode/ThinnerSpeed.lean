module

public import RangeMode.ThinnerProduct

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

set_option exponentiation.threshold 1024
namespace Params

def bill (c : Bulk.Core) := 16384+2*c.cost
theorem H_charge (a : Params) :
    16384+a.e.c.cost*(a.H.k+1) ≤ bill a.e.c*a.e.Z := by
  have hx : a.H.k+1 ≤ 2*a.e.Z := by have := a.e.wide; have := a.H_bound.2.2.2; omega
  have hh := Nat.mul_le_mul_left a.e.c.cost hx
  rw [Nat.mul_left_comm] at hh
  rw [bill,Nat.add_mul,Nat.mul_assoc 2]
  have := a.e.wide
  omega

theorem H_cost (a : Params) :
    Dense.classes a.core*(a.groups*a.H.time Dense.charge) ≤ bill a.e.c*a.B := by
  obtain ⟨_,ht,hk,_⟩ := a.H_bound
  rw [← Nat.mul_assoc]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^a.H.k)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul a.copies (Nat.le_trans ht
    (Nat.mul_le_mul a.H_charge a.small)))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_trans
    (a.e.power (by decide : 322+1+3 ≤ 1024)) hk))
  rw [Nat.pow_add a.e.Z (322+1) 3,Nat.pow_succ a.e.Z 322]
  exact Nat.le_of_eq (by ac_rfl)

theorem dense_time (a : Params) : Dense.time a.core ≤ (3000+bill a.e.c)*a.B := by
  change 128+Dense.classes a.core*(1280+a.groups*a.H.time Dense.charge+1024*a.E) ≤ _
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (Dense.classes a.core) 1024, Nat.add_mul]
  have := a.H_cost
  have := a.chunk
  have := a.bp
  have := Nat.le_trans a.classes (Nat.le_trans (a.e.power (by decide : 130 ≤ 512)) a.strong)
  omega

def speed (c : Bulk.Core) := 5200000+3*bill c

end Params

namespace Row

theorem level_speed (s : Row) : s.level.time ≤ Params.speed s.e.c*s.B := by
  have ht : s.level.p.seekTime ≤ 600*s.B := by
    have := s.room
    change 258+138*(s.e.d+s.e.r-s.l+1) ≤ _
    omega
  have hh := s.dense_time
  rw [Nat.add_mul] at hh
  rw [Level.time,Params.speed,Nat.add_mul,Nat.mul_assoc 3]
  change 168+s.level.p.seekTime+3*(1024+(2272+Dense.time s.core+1700000*s.B)+5120*s.B) ≤ _
  have := s.bp; omega

end Row

namespace Params

def board (a : Params) : Board where
  p := a.common
  v := a.e.r
  f := a.layer
  z := a.fine
  b := a.a-a.e.r
  pages := a.pages
  T := speed a.e.c*a.B
  whole := by change decide (min 0 a.e.r = 0) = true; simp
  fine := a.bottom
  fineB := rfl
  fineQ := a.eq_q.symm
  micro := rfl
  cells := a.jumps
  ratio := a.ratio
  width := fun l _ => a.spacing l
  budget := by
    intro l _
    change 4*(a.common.Q*a.common.B) ≤ (a.row l).band.U*(a.row l).F
    rw [a.covered,(a.row l).volume]
    change 4*(a.Q*a.B) ≤ 8*(a.Q*a.B); omega
  speed := fun l _ => (a.row l).level_speed

def factorT (c : Bulk.Core) := 6000+2*speed c

theorem time (a : Params) : a.board.time ≤ factorT a.e.c*a.B := by
  have := a.room
  change 128+(260+32*(a.e.r+1)+2*(speed a.e.c*a.B)+
    (230+138*(a.e.d+1)+84*a.B))+3000*a.B+1000 ≤ _
  rw [factorT,Nat.add_mul,Nat.mul_assoc 2]
  omega

end Params

end RangeMode.Thinner
