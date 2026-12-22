module

public import RangeMode.BandSpeed

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Params
set_option exponentiation.threshold 1024

theorem enough (a : Params) {i : Nat} (hi : i < a.u) :
    8*(a.common.Q*a.common.B) ≤ (a.level i).D*(a.level i).F := by
  rw [a.covered,a.level_freq (Nat.le_of_lt hi),level,dite_eq_left hi,← a.peak]
  have hh : a.freq 0=a.V*a.t^2 := by simpa using a.freq_eq (Nat.zero_le _)
  rw [hh,← a.freq_eq (Nat.le_of_lt hi)]
  change 8*(a.w^2*a.slab*(a.freq i*2^(2*i))) ≤ a.w^2*a.blockWidth i*a.freq i
  exact Nat.le_of_eq (by unfold blockWidth; ac_rfl)

theorem start (a : Params) : (a.level 0).p.u = a.t := by
  by_cases h : 0 < a.u
  · rw [level,dite_eq_left h]
    change 2^(a.r-0)=a.t; rw [Nat.sub_zero,a.eq]
  rw [show 0=a.u by omega,a.last_eq]
  change a.stride a.u=a.t
  rw [show a.u=0 by omega,stride,Nat.sub_zero,a.eq]

def stack (a : Params) : Stack a.common where
  u := a.u
  f := a.level
  T := layerT a.c*a.B
  speed := fun _ h => a.level_time h
  top := by
    rw [a.covered,a.level_freq (Nat.zero_le _),a.last_eq]
    exact Nat.le_of_eq a.peak.symm
  bottom := by rw [a.last_eq]; rfl
  gap := by
    intro i hi
    rw [a.level_freq (Nat.le_of_lt hi),a.level_freq hi]
    exact a.fall hi
  guard := fun _ h => a.enough h
  error := by intro i hi; rw [a.level_freq hi,a.start]; exact a.guard hi

def board (a : Params) : Board where
  p := a.common
  f := a.stack
  z := a.fine
  b := a.b
  pages := a.pages
  fine := by
    rw [a.covered]; change a.Q*a.B ≤ a.sim.D*a.V
    rw [a.dim,a.v_d]; exact Nat.le_refl _
  fineB := rfl
  fineQ := a.eq_q.symm
  micro := rfl
  cells := by rw [a.eq_d,a.eq_q]; exact a.jumps


theorem many (a : Params) : a.u+1 ≤ a.t := by have := a.distance; have := a.slack; omega

theorem time (a : Params) : a.board.time ≤ factorT a.c*a.B := by
  have := a.room
  have := a.bp
  have := Nat.le_trans a.many (Nat.le_trans a.tiny a.zB)
  change 128+(512+512*(a.q-a.r-(a.v+2*a.r)+1)+
    (536+32*a.u+3*(layerT a.c*a.B))+
    (230+138*(a.q-a.r-(a.v+2*a.r)+1)+84*a.B))+3000*a.B+1000 ≤ _
  rw [factorT,layerT,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 72,Nat.mul_assoc 24]
  omega

end Params

end RangeMode.Band
