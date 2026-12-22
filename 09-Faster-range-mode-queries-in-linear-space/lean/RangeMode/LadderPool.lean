module

public import RangeMode.LadderPlan

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

namespace Stage

def pool (s : Stage) := Family.pool s.e.sim s.shape.C

theorem step_size {s : Stage} {w : Nat} (hw : w ≤ s.e.t) :
    s.pool.stepSize w ≤ 2*s.e.area 17 := by
  rw [Nat.two_mul,Sim.stepSize]
  refine Nat.add_le_add (s.e.seed_le _) ?_
  have hh : s.pool.H = s.e.Z^2 := by
    change 2^(2*s.e.t) = (2^s.e.t)^2
    rw [Nat.mul_comm 2,Nat.pow_mul]
  rw [hh]
  change s.e.Z^2*(s.shape.C*(s.e.Z*(s.e.G*s.e.sim.recSize w))) ≤ _
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul s.codes (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Scheme.rec_size hw)))))
  rw [Scheme.area,show (17:Nat)=2+(8+(1+6)) by decide,Nat.pow_add s.e.Z 2 (8+(1+6)),
    Nat.pow_add s.e.Z 8 (1+6),Nat.pow_add s.e.Z 1 6,Nat.pow_one]
  exact Nat.le_of_eq (by ac_rfl)

theorem record_space {s : Stage} {ws : List Nat} (hs : s.e.sim.safe ws) :
    s.pool.space ws ≤ ws.length * (2*s.e.area 17) := by
  induction ws with
  | nil => simp [Sim.space]
  | cons w ws ih =>
    rw [Sim.safe] at hs
    rw [Sim.space,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih hs.2.2) (step_size hs.1.hi)

theorem pool_space (s : Stage) : s.pool.costs*s.e.Z ≤ 4*s.e.N := by
  have h : (stages s.e.t).length ≤ s.e.Z := by
    rw [stages_len]
    exact Nat.le_trans s.e.passes (Nat.le_trans s.e.slow s.e.tiny)
  have hs : s.pool.space (stages s.e.t) ≤ s.e.Z * (2*s.e.area 17) :=
    Nat.le_trans (record_space (stages_safe s.e.eq)) (Nat.mul_le_mul_right _ h)
  rw [Sim.costs,Nat.add_mul,show 4*s.e.N=2*s.e.N+2*s.e.N by omega]
  apply Nat.add_le_add
  · change s.shape.C*(s.e.Z*(s.e.G*2))*s.e.Z ≤ _
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s.codes))
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Scheme.compressed (e := s.e) (by decide : 10 ≤ 62)))
    rw [Scheme.area,Nat.pow_succ s.e.Z 9,Nat.pow_succ s.e.Z 8]
    exact Nat.le_of_eq (by ac_rfl)
  · change s.e.Z*(s.e.Z*s.pool.space (stages s.e.t))*s.e.Z ≤ _
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)))
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Scheme.compressed (e := s.e) (by decide : 21 ≤ 62)))
    rw [Scheme.area,Scheme.area,Nat.pow_succ s.e.Z 20,Nat.pow_succ s.e.Z 19,
      Nat.pow_succ s.e.Z 18,Nat.pow_succ s.e.Z 17]
    exact Nat.le_of_eq (by ac_rfl)

end Stage

namespace Scale

theorem entry_size (a : Scale) (side : Bool) : (a.plan side).entrySize*a.e.Z ≤ 8*a.e.N := by
  have ht : 4*(2+(a.e.t+1)) ≤ 8*a.e.Z := by have := a.e.tiny; have := a.e.wide; omega
  change a.e.frame.Q*(a.e.G*(4*(2+(a.e.t+1))))*a.e.Z ≤ _
  rw [a.e.frame_Q]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Scheme.compressed (e := a.e) (by decide : 2 ≤ 62)))
  rw [Scheme.area,Nat.pow_two]; exact Nat.le_of_eq (by ac_rfl)

end Scale

end RangeMode.Ladder
