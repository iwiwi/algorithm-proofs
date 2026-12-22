module

public import RangeMode.SweepFilter

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Screen

theorem zp (s : Screen) : 0 < s.Z := Nat.pow_pos (by decide)
theorem zt (s : Screen) : s.t < s.Z := Nat.lt_two_pow_self
theorem wide (s : Screen) : 16 ≤ s.Z := by
  have := s.large_t; have := s.zt; have := s.large; omega
theorem exponent (s : Screen) {i j : Nat} (h : i ≤ j) : s.Z^i ≤ s.Z^j :=
  Nat.pow_le_pow_right s.zp h
theorem stage_length (s : Screen) : s.rounds ≤ s.Z := by
  exact s.zp

theorem small_length (s : Screen) (i : Nat) : 1+(s.shape i).a ≤ s.Z := by
  have ht : (s.shape i).a ≤ s.t := s.wt; have := s.zt; omega

theorem descriptors {s : Screen} {i : Nat} (hi : i ≤ s.rounds) :
    (s.shape i).size ≤ s.Z^6 := by
  have ht : (s.shape i).a+1 ≤ s.Z := by rw [Nat.add_comm]; exact s.small_length _
  have hb : (s.shape i).low ≤ s.Z^3 := by
    have hi' : i ≤ 1 := hi
    have hx : 2^(s.r-1+i)*(s.w*s.tail) ≤ 2^(s.r*3) := by
      have := s.large
      apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : s.r-1+i ≤ s.r)) s.tailfit)
      change 2^s.r*(s.t*s.t) ≤ _
      rw [← Nat.pow_two,s.eq,← Nat.pow_mul,← Nat.pow_add,show s.r+s.r*2=s.r*3 by omega]; exact Nat.le_refl _
    apply Nat.le_trans (Nat.pow_le_pow_left hx s.w)
    change (2^(s.r*3))^s.w ≤ (2^s.t)^3
    rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_right_comm]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ s.capacity)
  have he : (s.shape i).masks ≤ s.Z^2 := by
    change 2^(2*s.w)≤(2^s.t)^2
    rw [← Nat.pow_mul,Nat.mul_comm s.t]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ s.wt)
  rw [Sift.Format.size,show (6:Nat)=1+2+3 by decide,Nat.pow_add s.Z (1+2) 3,
    Nat.pow_add s.Z 1 2,Nat.pow_one]
  rw [show s.Z^3=s.Z*s.Z^2 from Nat.pow_succ'] at hb
  exact Nat.mul_le_mul (Nat.mul_le_mul ht he) hb

theorem replies {s : Screen} {i : Nat} (_hi : i < s.rounds) :
    (s.stage i).replies ≤ s.Z^5 := by
  have := s.capacity; have := s.wt
  change (2^(4*s.r+1))^s.w ≤ (2^s.t)^5
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.succ_mul,Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem transition {s : Screen} {i : Nat} (hi : i < s.rounds) :
    (s.stage i).cells ≤ s.Z^23 := by
  have ha := replies hi
  have hb : (s.stage i).p.size ≤ s.Z^6 := descriptors (Nat.le_of_lt hi)
  have hc : (s.stage i).q.size ≤ s.Z^6 := descriptors hi
  have hh := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hc (Nat.mul_le_mul hb
    (Nat.mul_le_mul ha (Nat.mul_le_mul_right 4 ha))))
  apply Nat.le_trans hh
  have h8 : 2*4 ≤ s.Z := by have := s.wide; omega
  rw [show (23:Nat)=1+6+6+5+5 by decide,Nat.pow_add s.Z (1+6+6+5) 5,
    Nat.pow_add s.Z (1+6+6) 5,Nat.pow_add s.Z (1+6) 6,Nat.pow_add s.Z 1 6,Nat.pow_one]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ h8))))
  exact Nat.le_of_eq (by ac_rfl)

end Screen

end RangeMode.Sweep
