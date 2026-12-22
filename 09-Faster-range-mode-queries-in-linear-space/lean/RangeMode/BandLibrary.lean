module

public import RangeMode.BandExtra

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Params
set_option exponentiation.threshold 1024

theorem patterns (a : Params) : a.zone.types ≤ a.Z^19 := by
  have ht : 2 ≤ a.t := by have := a.slack; omega
  have hp : a.t^16+1 ≤ a.t^17 := by
    have h₁ := Nat.pow_pos a.tp (n := 16)
    have h₂ := Nat.mul_le_mul_left (a.t^16) ht
    rw [Nat.pow_succ a.t 16]; omega
  have hh := Nat.pow_le_pow_left (Nat.mul_le_mul hp (Nat.pow_le_pow_left a.wt 2)) a.w
  apply Nat.le_trans hh
  rw [← Nat.pow_add,← Nat.pow_mul,a.eq,← Nat.pow_mul]
  have hx : a.r*((17+2)*a.w) ≤ a.t*19 := by
    rw [Nat.mul_left_comm,Nat.mul_comm a.t]
    exact Nat.mul_le_mul_left _ a.capacity
  unfold Z
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) hx


theorem delay_le (a : Params) : a.screen.delay ≤ a.Z :=
  Nat.le_trans (show 8*a.r ≤ 2^a.r by have := eight a.big; omega) (Nat.le_trans (Nat.le_of_eq a.eq.symm) a.tiny)

theorem contexts (a : Params) : a.screen.contexts = a.G*a.Z^8 := by
  change a.G*2^(2*a.t)*2^(2*a.t)*2^(2*(2*a.t)) = _
  rw [Z,← Nat.pow_mul,Nat.mul_assoc a.G,Nat.mul_assoc a.G,
    ← Nat.pow_add,← Nat.pow_add,show 2*a.t+2*a.t+2*(2*a.t)=a.t*8 by omega]

theorem volume (a : Params) : a.grid.volume*a.t ≤ a.W := by
  have hb : a.bins.Z = a.Z := by
    change 2^(2^a.r)=2^a.t; rw [a.eq]
  have hu : a.grid.bins.size ≤ a.Q*a.Z^25 := by
    have hh := a.bins.within
    rw [hb] at hh
    exact Nat.le_trans hh (Nat.mul_le_mul_right _ a.BQ)
  have he : a.grid.entries ≤ a.Z*a.Z^19*(a.G*a.Z^8) := by
    change a.screen.delay*a.zone.types*a.screen.contexts ≤ _
    rw [a.contexts]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul a.delay_le a.patterns)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul he hu))
  apply Nat.le_trans _ (a.scaled (by decide : 53 ≤ 59))
  rw [show (53:Nat)=1+19+8+25 by decide,Nat.pow_add a.Z (1+19+8) 25,
    Nat.pow_add a.Z (1+19) 8,Nat.pow_add a.Z 1 19,Nat.pow_one]
  exact Nat.le_of_eq (by ac_rfl)

theorem library (a : Params) : a.grid.words*a.t ≤ 14*a.W ∧ a.grid.patchSize*a.t ≤ 33*a.W := by
  have hh := a.scaledG
  have ht : a.screen.delay * (a.G*(32*a.B))*a.t ≤ 32*a.W := by
    apply Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul a.delay_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 32 a.BQ))))
    apply Nat.le_trans _ (Nat.mul_le_mul_left 32 (a.scaled (by decide : 1 ≤ 59)))
    rw [Nat.pow_one]; exact Nat.le_of_eq (by ac_rfl)
  have hx : a.grid.room*a.t ≤ 12*a.W := by
    change a.G*(a.G*12)*a.t ≤ _
    rw [← Nat.mul_assoc,Nat.mul_comm _ 12,Nat.mul_assoc 12]
    exact Nat.mul_le_mul_left _ hh
  have := a.volume
  change (a.grid.room + (a.grid.volume+a.grid.volume))*a.t ≤ _ ∧
    (a.G*a.G+a.screen.delay*(a.G*(32*a.B)))*a.t ≤ _
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]; omega

theorem screen_size (a : Params) : a.screen.words*a.t ≤ a.W := by
  have hs := Screen.words_le (s := a.screen) a.common.dq
  change a.screen.words ≤ a.G*a.common.Q*a.Z^25 at hs
  rw [a.eq_q] at hs
  exact Nat.le_trans (Nat.mul_le_mul_right _ hs) (a.scaled (by decide))

theorem menu (a : Params) : a.G*a.B*a.t ≤ a.W :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a.G a.BQ)) a.scaled0

theorem common_space (a : Params) (A : List Nat) : a.common.words A*a.t ≤ 96*a.W := by
  have := a.screen_size; have := a.menu
  have := a.scaleD; have := a.extra_space a.grid rfl (a.common.P A); have := a.library
  change (a.G*a.B+(a.screen.words+(a.grid.words+(a.grid.patchSize+a.grid.patchSize)))+
      (Dense.words a.core+a.grid.extra (a.common.P A)))*a.t ≤ _
  simp only [Nat.add_mul]; omega

end Params

end RangeMode.Band
