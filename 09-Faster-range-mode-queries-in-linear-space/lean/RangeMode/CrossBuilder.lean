module

public import RangeMode.CrossSeed

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Grid

theorem seed_bound (p : Grid) (hq : 0 < p.Q) :
    p.seedTime ≤ 50000*p.Q^2*p.s.B*(p.s.w^5)*(p.s.levels^2) := by
  let a := p.s.B*p.s.w^5*p.s.levels
  have hp : 0 < p.s.levels := Nat.zero_lt_succ _
  have hb : p.s.B ≤ a :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos p.s.hw)) (Nat.le_mul_of_pos_right _ hp)
  have ha : 0 < a := Nat.lt_of_lt_of_le p.s.hb hb
  have hs : p.s.costScan ≤ 20000*a := by
    apply Nat.le_trans p.s.scanWork
    unfold a; exact Nat.le_of_eq (by ac_rfl)
  have h1 : a ≤ p.Q*a := Nat.le_mul_of_pos_left _ hq
  have h2 : p.Q*a ≤ p.Q*(p.Q*a) := Nat.le_mul_of_pos_left _ hq
  have hc : 16+p.costPair ≤ 21000*a := by unfold costPair; omega
  have hv := Nat.mul_le_mul_left p.Q hc
  rw [Nat.mul_left_comm] at hv
  have he : 16+(16+p.Q*(16+p.costPair)) ≤ 21100*(p.Q*a) := by omega
  have hm := Nat.mul_le_mul_left p.Q he
  rw [Nat.mul_left_comm] at hm
  have hg : 64+2*p.costGrid ≤ 43000*(p.Q*(p.Q*a)) := by unfold costGrid; omega
  have hf := Nat.mul_le_mul (show p.s.N.log2 ≤ p.s.levels from Nat.le_succ _) hg
  rw [Nat.mul_left_comm _ 43000] at hf
  have h3 := Nat.le_mul_of_pos_left (p.Q*(p.Q*a)) hp
  rw [seedTime, Nat.pow_two,Nat.pow_two p.s.levels,show
      50000*(p.Q*p.Q)*p.s.B*p.s.w^5*(p.s.levels*p.s.levels) =
      50000*(p.s.levels*(p.Q*(p.Q*a))) by unfold a; ac_rfl]
  omega

end Grid

namespace Shape

theorem levels (b : Shape) : b.s.levels ≤ 4*b.e.L := by
  change ((2^b.e.L)^2*2^(20*b.e.r)).log2+1 ≤ _
  rw [← Nat.pow_mul,← Nat.pow_add,Nat.log2_two_pow]
  have := b.e.ample; have := b.e.small
  unfold Deep.Scheme.L; omega

theorem grid_square (b : Shape) : b.p.Q^2 ≤ b.e.N*b.e.t^3 := by
  rw [Nat.pow_two,b.Q_eq,← b.e.cover,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ b.ratio

theorem prep (b : Shape) :
    b.p.seedTime ≤ 800000*b.p.Q*b.e.N*b.e.L^7 := by
  have hq : 0 < b.p.Q := Nat.mul_pos (Nat.mul_pos b.e.dp b.wp) b.wp
  have hw : b.p.s.w ≤ b.e.L := Nat.le_trans b.wt
    (by have := b.e.ample; unfold Deep.Scheme.L; omega)
  apply Nat.le_trans (b.p.seed_bound hq)
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 5))
    (Nat.pow_le_pow_left b.levels 2))
  rw [Nat.pow_two,show (800000:Nat)=50000*4^2 by decide,← b.total_eq,Grid.reserve,
    show b.p.Y=1 from rfl,Nat.mul_one,Nat.mul_pow,show (7:Nat)=5+2 by decide,Nat.pow_add]
  change 50000*(b.p.Q*b.p.Q)*b.p.s.B*b.e.L^5*(4^2*b.e.L^2) ≤
    50000*4^2*b.p.Q*(b.p.Q*b.p.s.B)*(b.e.L^5*b.e.L^2)
  exact Nat.le_of_eq (by ac_rfl)

theorem prep_rate (b : Shape) :
    b.p.seedTime^2 ≤ 800000^2*b.e.N^3*b.e.L^17 := by
  have ht : b.e.t ≤ b.e.L := by have := b.e.ample; unfold Deep.Scheme.L; omega
  have hq := Nat.le_trans b.grid_square (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))
  apply Nat.le_trans (Nat.pow_le_pow_left b.prep 2)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ hq)))
  rw [← Nat.pow_mul,Nat.pow_succ b.e.N 2,show (17:Nat)=3+7*2 by decide,Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

end Shape

end RangeMode.Cross
