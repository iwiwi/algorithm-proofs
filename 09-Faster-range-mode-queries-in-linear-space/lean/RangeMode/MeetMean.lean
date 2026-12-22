module

public import RangeMode.MeetQuery

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Shape

def mass (p : Shape) (l r : Items) := p.m + p.t*l.trueHits r

theorem mean_cap {p : Shape} {l r : Items} {i : Nat}
    (hl : l.fits p) (hr : r.fits p) (hi : i ≤ p.depth) :
    2^i*total p.seeds (fun s => p.upper l r s i) ≤ 12*(p.seeds*p.mass l r) := by
  cases i with
  | zero =>
    simp only [upper,total_const,Nat.pow_zero,Nat.one_mul,P,mass,Nat.mul_add]
    rw [Nat.mul_left_comm p.seeds 2]; omega
  | succ i =>
    have hh := Items.aggregate hl hr hi
    have ht : 2^i ≤ p.t := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hi)
    have hu : 2^i*l.trueHits r+6*p.m ≤ 6*p.mass l r := by
      have := Nat.mul_le_mul_right (l.trueHits r) ht
      unfold mass; omega
    have hv := Nat.le_trans hh (Nat.mul_le_mul_left _ hu)
    simp only [upper,Nat.pow_succ', Nat.mul_assoc 2]
    rw [Nat.mul_left_comm p.seeds 6] at hv
    omega

theorem mean_price {p : Shape} {l r : Items} {i : Nat}
    (hl : l.fits p) (hr : r.fits p) (hi : i ≤ p.depth) :
    total p.seeds (fun s => p.price l r s i)*2^(i/2) ≤
      18*(p.seeds*p.mass l r) := by
  have ht : 3*p.n i*p.t*2^(i/2) ≤ 6*p.mass l r := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < 2) (by omega : i/2 ≤ i)))
    rw [Nat.mul_assoc 3,Nat.mul_assoc 3,Nat.mul_right_comm (p.n i),p.nm hi,P,mass]
    omega
  have hu := Nat.mul_le_mul_left p.seeds ht
  rw [Nat.mul_left_comm p.seeds 6] at hu
  simp only [price,total_add,total_const,total_scale,Nat.add_mul]
  rw [Nat.mul_assoc p.seeds,Nat.mul_right_comm (zeta i),zeta_mul]
  have := mean_cap hl hr hi
  omega

theorem mean {p : Shape} {l r : Items} (hl : l.fits p) (hr : r.fits p) :
    total p.seeds (p.quote l r) ≤ 86*(p.seeds*p.mass l r) := by
  have h := halves (p.depth+1) (fun i hi => mean_price hl hr (Nat.le_of_lt_succ hi))
  have ht : total p.seeds (fun s => total (p.depth+1) (p.price l r s)) ≤
      4*(18*(p.seeds*p.mass l r)) := by
    rw [total_flip (f := p.price l r)]
    exact h
  have hh := Items.aggregate hl hr (Nat.lt_succ_self p.r)
  change p.t*_ ≤ p.seeds*(p.t*_+_) at hh
  unfold quote
  rw [total_add,total_add,total_const,total_scale]
  rw [Nat.mul_left_comm p.seeds 8]
  unfold mass at *
  simp only [Nat.mul_add p.seeds,Nat.mul_left_comm p.seeds 6] at *
  omega

end Shape

end RangeMode.Meet
