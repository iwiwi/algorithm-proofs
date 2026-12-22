module

public import RangeMode.ClipExpectation

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

namespace Tile

theorem mean_limit {p : Tile} {l r f : Items} {i : Nat}
    (h : p.Fits l r f) (hi : i ≤ p.steps) :
    p.scale*zeta (p.d+i)*2^(i/2)*total p.seeds (fun s => p.limit l r f s i) ≤
      p.seeds*(24*p.mass l r f) := by
  cases i with
  | zero =>
    rw [Nat.add_zero,show 2^((0:Nat)/2)=1 by decide,Nat.mul_one]
    apply Nat.le_trans (first_weight h)
    apply Nat.mul_le_mul_left
    simp only [mass,Nat.mul_add p.scale]; omega
  | succ i =>
    apply Nat.le_trans (later_weight h hi)
    apply Nat.mul_le_mul_left
    simp only [mass,Nat.mul_add p.scale]; omega

theorem mean_price {p : Tile} {l r f : Items} {i : Nat}
    (h : p.Fits l r f) (hi : i ≤ p.steps) :
    (p.scale*total p.seeds (fun s => p.price l r f s i))*2^(i/2) ≤
      p.seeds*(30*p.mass l r f) := by
  have ht : p.scale*(3*p.n (p.d+i)*p.t)*2^(i/2) ≤ 6*p.mass l r f := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < 2) (by omega : i/2 ≤ i)))
    rw [show p.scale*(3*p.n (p.d+i)*p.t)*2^i = 3*(p.n (p.d+i)*2^(p.d+i)*p.t) by
      rw [scale,Nat.pow_add]; ac_rfl,p.nm (valid hi),mass]
    change 3*(2*p.m) ≤ _; omega
  have hl := Nat.mul_le_mul_left p.seeds ht
  have hu := mean_limit h hi
  simp only [price,total_add,total_const,total_scale,Nat.mul_add p.scale,Nat.add_mul]
  rw [Nat.mul_left_comm p.scale p.seeds,Nat.mul_assoc p.seeds,
    ← Nat.mul_assoc p.scale (zeta _),Nat.mul_right_comm (p.scale*zeta _)]
  rw [Nat.mul_left_comm p.seeds 6] at hl
  rw [Nat.mul_left_comm p.seeds 24] at hu
  rw [Nat.mul_left_comm p.seeds 30]; omega

theorem mean_stream {p : Tile} {l r f : Items} (h : p.Fits l r f) :
    p.scale*total p.seeds (fun s => total (p.steps+1) (p.price l r f s)) ≤
      p.seeds*(120*p.mass l r f) := by
  have he := Ladder.halves (p.steps+1) (fun i hi => mean_price h (Nat.le_of_lt_succ hi))
  rw [total_flip (f := p.price l r f),← total_scale]
  apply Nat.le_trans he
  rw [Nat.mul_left_comm,← Nat.mul_assoc 4 30]; exact Nat.le_refl _

theorem final_mean {p : Tile} {l r f : Items} (h : p.Fits l r f) :
    p.scale*(p.t*total p.seeds (fun s => l.hits r p.toShape s p.r)) ≤
      p.seeds*(24*p.mass l r f) := by
  have hh : p.scale*p.t ≤ 4*2^(2*p.r) := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (by decide))
    rw [Nat.two_mul,Nat.pow_add]
    exact Nat.mul_le_mul_right _ p.max_scale
  have hu := rescale (Nat.pow_pos (by decide)) hh
    (Items.rapid h.left h.right (Nat.lt_succ_self p.r))
  rw [← Nat.mul_assoc]
  apply Nat.le_trans hu
  apply Nat.mul_le_mul_left
  rw [Nat.mul_assoc,mass,Nat.mul_add p.scale]
  omega

end Tile

end RangeMode.Clip
