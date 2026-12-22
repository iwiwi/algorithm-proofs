module

public import RangeMode.SparsePassResult

@[expose] public section

namespace RangeMode.SparsePass
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Band

theorem zp (s : Band) : 0 < s.Z := Nat.pow_pos (by decide)
theorem zt (s : Band) : s.t < s.Z := Nat.lt_two_pow_self
theorem wide (s : Band) : 16 ≤ s.Z := by
  have := s.large_t; have := s.zt; have := s.large; omega
theorem exponent (s : Band) {i j : Nat} (h : i ≤ j) : s.Z^i ≤ s.Z^j :=
  Nat.pow_le_pow_right s.zp h
theorem stage_length (s : Band) : s.rounds ≤ s.Z := by
  have := s.large_t; have := s.zt; unfold rounds; omega

theorem stretch {s : Band} {i : Nat} (hi : i ≤ s.rounds) :
    (s.l+i)*s.slots i ≤ 2*s.t := by
  have hh : s.l+i ≤ 2*zeta (s.l+i) := by
    have h : Ladder.half (s.l+i) < zeta (s.l+i) := Nat.lt_two_pow_self
    unfold Ladder.half at h; omega
  rw [← s.lanes i hi,Nat.mul_comm (s.slots i),← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hh

theorem small_length (s : Band) (i : Nat) : 1+(s.shape i).a ≤ s.Z :=
  by have ht : (s.shape i).a ≤ s.t := (s.shape i).slots; have := s.zt; omega

theorem descriptors {s : Band} {i : Nat} (hi : i ≤ s.rounds) :
    (s.shape i).size ≤ s.Z^5 := by
  have ht : (s.shape i).a+1 ≤ s.Z := by rw [Nat.add_comm]; exact s.small_length _
  have hb : (s.shape i).low ≤ s.Z^2 := by
    change (2^(s.l+i))^(s.slots i) ≤ (2^s.t)^2
    rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm s.t]
    exact Nat.pow_le_pow_right (by decide) (stretch hi)
  have he : (s.shape i).masks = s.Z^2 := by
    change 2^(2*s.t)=(2^s.t)^2
    rw [Nat.mul_comm 2,Nat.pow_mul]
  rw [Sift.Format.size,he,show (5:Nat)=1+2+2 by decide,Nat.pow_add s.Z (1+2) 2,
    Nat.pow_add s.Z 1 2,Nat.pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) hb

theorem replies {s : Band} {i : Nat} (hi : i < s.rounds) :
    (s.stage i).replies ≤ s.Z^5 := by
  have ha := stretch (Nat.le_of_lt hi)
  have hb : s.slots i ≤ s.t := (s.shape i).slots
  have hh : s.l*s.slots i ≤ (s.l+i)*s.slots i := Nat.mul_le_mul_right _ (by omega)
  change (2^(s.len i+1))^s.slots i ≤ (2^s.t)^5
  rw [← Nat.pow_mul,← Nat.pow_mul,len,Nat.succ_mul,Nat.add_mul (s.l+i),Nat.mul_comm s.t]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem transition {s : Band} {i : Nat} (hi : i < s.rounds) :
    (s.stage i).cells ≤ s.Z^21 := by
  have ha := replies hi
  have hb : (s.stage i).p.size ≤ s.Z^5 := descriptors (Nat.le_of_lt hi)
  have hc : (s.stage i).q.size ≤ s.Z^5 := descriptors hi
  have hh := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hc (Nat.mul_le_mul hb
    (Nat.mul_le_mul ha (Nat.mul_le_mul_right 4 ha))))
  apply Nat.le_trans hh
  have h8 : 2*4 ≤ s.Z := by have := s.wide; omega
  rw [show (21:Nat)=1+5+5+5+5 by decide,Nat.pow_add s.Z (1+5+5+5) 5,
    Nat.pow_add s.Z (1+5+5) 5,Nat.pow_add s.Z (1+5) 5,Nat.pow_add s.Z 1 5,Nat.pow_one]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ h8))))
  exact Nat.le_of_eq (by ac_rfl)

end Band

end RangeMode.SparsePass
