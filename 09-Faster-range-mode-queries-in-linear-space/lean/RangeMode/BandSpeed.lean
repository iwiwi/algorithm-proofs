module

public import RangeMode.BandProduct

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

set_option exponentiation.threshold 1024
namespace Params

def bill (c : Bulk.Core) := 16384+2*c.cost
theorem H_charge (a : Params) :
    16384+a.c.cost*(a.H.k+1) ≤ bill a.c*a.Z := by
  have hx : a.H.k+1 ≤ 2*a.Z := by have := a.wide; have := a.H_bound.2.2.2; omega
  have hh := Nat.mul_le_mul_left a.c.cost hx
  rw [Nat.mul_left_comm] at hh
  rw [bill,Nat.add_mul,Nat.mul_assoc 2]
  have := a.wide
  omega

theorem H_cost (a : Params) :
    Dense.classes a.core*(a.groups*a.H.time Dense.charge) ≤ bill a.c*a.B := by
  obtain ⟨_,ht,hk,_⟩ := a.H_bound
  rw [← Nat.mul_assoc]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^a.H.k)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul a.copies (Nat.le_trans ht
    (Nat.mul_le_mul a.H_charge a.small)))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_trans
    (a.power (by decide : 322+1+4 ≤ 1024)) hk))
  rw [Nat.pow_add a.Z (322+1) 4,Nat.pow_succ a.Z 322]
  exact Nat.le_of_eq (by ac_rfl)

theorem dense_time (a : Params) : Dense.time a.core ≤ (3000+bill a.c)*a.B := by
  change 128+Dense.classes a.core*(1280+a.groups*a.H.time Dense.charge+1024*a.E) ≤ _
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (Dense.classes a.core) 1024, Nat.add_mul]
  have := a.H_cost
  have := a.chunk
  have := a.bp
  have := Nat.le_trans a.classes (Nat.le_trans (a.power (by decide : 130 ≤ 1024)) a.strong)
  omega

def layerT (c : Bulk.Core) := 20000000000000+24*bill c
def factorT (c : Bulk.Core) := 70000000000000+72*bill c

theorem seek_time (a : Params) {i : Nat} (hi : i ≤ a.u) : (a.span i hi).seekTime ≤ 600*a.B := by
  change 258+138*(a.q-a.v-a.r-2*i+1) ≤ _
  have := a.room; omega

def level (a : Params) (i : Nat) : Layer a.common :=
  if hi : i < a.u then (a.strip i hi).layer else a.last.layer

theorem last_eq (a : Params) : a.level a.u = a.last.layer := by simp [level]

theorem level_freq (a : Params) {i : Nat} (hi : i ≤ a.u) : (a.level i).F = a.freq i := by
  rcases Nat.eq_or_lt_of_le hi with hh|hh
  · subst i; rw [a.last_eq]; rfl
  rw [level,dite_eq_left hh]; rfl

theorem level_time (a : Params) {i : Nat} (hi : i ≤ a.u) :
    (a.level i).time ≤ layerT a.c*a.B := by
  have hv := a.dense_time
  rw [Nat.add_mul] at hv
  have := a.bp
  have hs := a.seek_time hi
  rw [layerT,Nat.add_mul,Nat.mul_assoc 24]
  rcases Nat.eq_or_lt_of_le hi with hh|hh
  · subst i
    rw [a.last_eq]
    change 296+(a.span a.u hi).seekTime+3*(8*(1024+
      (6464+Dense.time a.core+487000000*a.B+32)+5120*a.B)) ≤ _
    omega
  rw [level,dite_eq_left hh]
  change 296+(a.span i hi).seekTime+3*(8*(1024+
    (6464+Dense.time a.core+682000000000*a.B+32)+5120*a.B)) ≤ _
  omega

end Params

end RangeMode.Band
