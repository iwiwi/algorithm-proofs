module

public import RangeMode.BalanceTable

@[expose] public section

namespace RangeMode.Tint
open Probe Packed Thin Digits Deep Fringe Ladder Meet Clip Sweep

theorem wild (p : Clip.Tile) (l r f : Items) (s : Nat) (hl : l.fits p.toShape) :
    256*p.t+p.bill l r f s ≤ p.Z^4 := by
  have hz : p.t ≤ p.Z := Nat.le_of_lt p.small
  have hh : p.steps+1 ≤ p.Z := by
    have := p.large; have := p.tall
    unfold Clip.Tile.steps Meet.Shape.depth; omega
  have hc : p.box.count (p.mask f s) ≤ 3*p.Z := by
    have hx := Nat.le_trans (Nat.div_le_self p.H p.box.q.n) p.smallH
    have hy := Nat.le_trans (Nat.div_le_self (weight p.H (p.mask f s)) p.box.q.a)
      (Nat.le_trans (Subset.weight_bound ..) p.smallH)
    change p.H/p.box.q.n+weight p.H (p.mask f s)/p.box.q.a+1 ≤ _
    have := p.wide; omega
  have hb : p.baseCost f s ≤ 5*p.Z^2 := by
    have := p.num p.d
    rw [Clip.Tile.baseCost,Nat.pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) hz
  have hl' := Nat.le_trans hl.1 (Nat.le_trans (Nat.le_mul_of_pos_left p.m
    (by decide : 0 < 2)) p.sizeP)
  have h₀ (i : Nat) : p.limit l r f s i ≤ p.Z := by
    cases i with
    | zero => exact Nat.le_trans (Subset.weight_bound ..) hl'
    | succ i => exact Nat.le_trans (Subset.weight_bound ..) hl'
  have h₁ (i : Nat) (hi : i < p.steps+1) : p.price l r f s i ≤ 4*p.Z^2 := by
    have he : zeta (p.d+i) ≤ p.Z := by
      apply Nat.le_trans _ hz
      have := Clip.Tile.valid (p := p) (Nat.le_of_lt_succ hi)
      apply Nat.pow_le_pow_right (by decide)
      unfold Ladder.half; unfold Meet.Shape.depth at *; have := p.large; omega
    rw [Clip.Tile.price,show 4*p.Z^2=3*p.Z*p.Z+p.Z*p.Z by rw [Nat.pow_two,Nat.mul_assoc]; omega]
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ (p.num _)) hz)
      (Nat.mul_le_mul he (h₀ i))
  have hd := Nat.le_trans (total_bound h₁) (Nat.mul_le_mul_right _ hh)
  rw [Nat.mul_left_comm,← Nat.pow_succ'] at hd
  have hf : p.t*l.hits r p.toShape s p.r ≤ p.Z^2 :=
    Nat.le_trans (Nat.mul_le_mul hz (Nat.le_trans (Subset.weight_bound ..) hl'))
      (Nat.le_of_eq (Nat.pow_two _).symm)
  have hw : 256 ≤ p.Z := Nat.le_trans (show 256 ≤ p.t from
    Nat.pow_le_pow_right (by decide : 0 < 2) p.large) hz
  have hv : 256*p.t ≤ p.Z^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hw hz
  have hu := p.bigger (by decide : 2 ≤ 3)
  have := Nat.mul_le_mul_left (p.Z^3) p.wide
  change total (p.steps+1) _ ≤ 4*p.Z^3 at hd
  rw [Nat.pow_succ p.Z 3,Clip.Tile.bill]; omega

end RangeMode.Tint
