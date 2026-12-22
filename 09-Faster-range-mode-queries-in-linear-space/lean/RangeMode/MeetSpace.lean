module

public import RangeMode.MeetMean

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Shape

theorem wide (p : Shape) : 32 ≤ p.Z := by
  have : p.t < p.Z := Nat.lt_two_pow_self
  have := p.large; have := p.tall; omega

theorem small (p : Shape) : p.t < p.Z := Nat.lt_two_pow_self

theorem slots (p : Shape) (i : Nat) : p.a i ≤ p.t := (p.shape i).slots

theorem budget {p : Shape} {i : Nat} (hi : i ≤ p.depth) :
    i*p.a i ≤ 2*p.t := by
  have hh : i ≤ 2*zeta i := by
    have h : Ladder.half i < zeta i := Nat.lt_two_pow_self
    unfold Ladder.half at h; omega
  rw [← p.lanes hi,Nat.mul_comm (p.a i),← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hh

theorem sharp {p : Shape} {i : Nat} (hi : i ≤ p.depth) : i*p.a i ≤ p.t := by
  have he (k : Nat) : 2*k ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ]
      cases k with
      | zero => decide
      | succ k => omega
  have hh : i ≤ zeta i := Nat.le_trans (by unfold Ladder.half; omega) (he (Ladder.half i))
  rw [← p.lanes hi,Nat.mul_comm (p.a i)]
  exact Nat.mul_le_mul_right _ hh

theorem descriptor {p : Shape} {i : Nat} (hi : i ≤ p.depth) :
    (p.shape i).size ≤ p.Z^5 := by
  have ht : p.a i+1 ≤ p.Z := Nat.lt_of_le_of_lt (p.slots i) p.small
  have hb : (p.shape i).low ≤ p.Z^2 := by
    change (2^i)^(p.a i) ≤ (2^p.t)^2
    rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm p.t]
    exact Nat.pow_le_pow_right (by decide) (budget hi)
  have he : (p.shape i).masks = p.Z^2 := by
    change 2^(2*p.t)=(2^p.t)^2
    rw [Nat.mul_comm 2,Nat.pow_mul]
  rw [Sift.Format.size,he,show (5:Nat)=1+2+2 by decide,Nat.pow_add p.Z (1+2) 2,
    Nat.pow_add p.Z 1 2,Nat.pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) hb

theorem sent {p : Shape} {i : Nat} (hi : i ≤ p.depth) :
    p.codes i ≤ p.Z^10 := by
  have ht : p.a i+1 ≤ p.Z := Nat.lt_of_le_of_lt (p.slots i) p.small
  have hb : (p.send i).low ≤ p.Z^6 := by
    change (4*2^i*2^(2*i))^(p.a i) ≤ (2^p.t)^6
    rw [show (4:Nat)=2^2 by decide,← Nat.pow_add,← Nat.pow_add,← Nat.pow_mul,← Nat.pow_mul]
    have := sharp hi; have := p.slots i
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm p.t,Nat.mul_assoc]
    omega
  have he : (p.send i).masks = p.Z^2 := by
    change 2^(2*p.t)=(2^p.t)^2
    rw [Nat.mul_comm 2,Nat.pow_mul]
  rw [codes,Sift.Format.size,he,show (10:Nat)=1+2+6+1 by decide, show p.Z^(1+2+6+1)=p.Z*p.Z^(1+2+6) from Nat.pow_succ',
    Nat.pow_add p.Z (1+2) 6,Nat.pow_add p.Z 1 2,Nat.pow_one]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) hb)

theorem tab {p : Shape} {i : Nat} (hi : i < p.depth) :
    (p.stage i).cells ≤ p.Z^13 := by
  have ha : (p.stage i).replies ≤ p.Z := Nat.pow_le_pow_right (by decide : 0 < 2) (p.slots i)
  have hb : (p.stage i).p.size ≤ p.Z^5 := descriptor (Nat.le_of_lt hi)
  have hc : (p.stage i).q.size ≤ p.Z^5 := descriptor hi
  have hh := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hc (Nat.mul_le_mul hb
    (Nat.mul_le_mul ha (Nat.mul_le_mul_right 4 ha))))
  apply Nat.le_trans hh
  have h8 : 2*4 ≤ p.Z := by have := p.wide; omega
  rw [show (13:Nat)=1+5+5+1+1 by decide,Nat.pow_add p.Z (1+5+5+1) 1,
    Nat.pow_add p.Z (1+5+5) 1,Nat.pow_add p.Z (1+5) 5,Nat.pow_add p.Z 1 5,Nat.pow_one]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ h8))))
  exact Nat.le_of_eq (by ac_rfl)

end Shape

end RangeMode.Meet
