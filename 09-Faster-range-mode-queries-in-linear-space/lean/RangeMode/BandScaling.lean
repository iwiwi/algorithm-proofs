module

public import RangeMode.BandChoose

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

open Cross.Wide (factorW cutoffW)

def coeff (c : Bulk.Core) (H : Nat) := 8*(2*factorW c H)^4

theorem scale (a : Params) : a.W*a.B^2*(a.t*(a.w*a.t^2)) = a.N^2 := by
  rw [Nat.mul_right_comm,← a.area,← a.QB,Nat.mul_pow,Nat.pow_two a.Q]

theorem degree {z : Params} {c : Bulk.Core} {H L T : Nat} (h : Choice c H L T z) :
    L^4 ≤ (2*factorW c H)^4*2*(L.log2+1)*(z.t*(z.w*z.t^2)) := by
  apply Nat.le_trans (Nat.pow_le_pow_left h.t 4)
  rw [Nat.mul_pow,show z.t^4=z.t*z.t*z.t^2 by rw [← Nat.pow_two,← Nat.pow_add]]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ h.w)))
  exact Nat.le_of_eq (by ac_rfl)

theorem scaling {z : Params} {H L n T : Nat} {c : Bulk.Core}
    (h : Choice c H L T z) (hi : 2^L ≤ 2*n) :
    z.W*z.B^2*L^4 ≤ coeff c H*n^2*(L.log2+1) := by
  have ha : z.N ≤ 2*n := by rw [Params.N,h.top]; exact hi
  apply Nat.le_trans (Nat.mul_le_mul_left _ (degree h))
  rw [Nat.mul_left_comm,scale]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2))
  rw [Nat.mul_pow 2 n,coeff,show (8:Nat)=2*2^2 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem linear {z : Params} {H L n : Nat} {c : Bulk.Core}
    (h : Choice c H L (2^L) z) (hi : 2^L ≤ 2*n) : z.W ≤ 4*n := by
  rcases h.large with hh|hh
  · have hq : 2 ≤ z.Q := Nat.le_trans (by decide : 2 ≤ 16) (Nat.le_trans z.wide
      (Nat.le_trans (Nat.le_trans (by simpa using z.power (by decide : 1 ≤ 1024)) z.strong) z.BQ))
    have hm := Nat.mul_le_mul_right z.B hq
    rw [z.QB,Params.N,h.top] at hm
    omega
  · omega

end RangeMode.Band
