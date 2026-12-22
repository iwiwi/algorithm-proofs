module

public import RangeMode.ClipVolume

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

namespace Tile

theorem roomH (p : Tile) : p.box.codes ≤ p.Z^10 := by
  have ht := Shape.sent (p := p.q) (Nat.le_of_lt p.before)
  exact Nat.le_trans (Nat.mul_le_mul_right p.box.q.size p.smallH) ht

theorem roomN (p : Tile) : p.box.p.n ≤ p.Z := by
  change 2^p.r*2^p.d ≤ 2^p.t
  rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by have := p.start; have := p.tall; omega)

theorem size (p : Tile) : p.box.size ≤ p.Z^18 := by
  have hn : p.box.n ≤ p.Z := p.num p.d
  have ha : p.box.one ≤ 2*p.Z := by
    have := p.roomN; have := p.wide; unfold Panel.one; omega
  have hc : p.box.cells ≤ 2*p.Z^17 := by
    have h₁ : p.box.p.size ≤ p.Z^5 := Shape.descriptor (Nat.le_of_lt p.before)
    apply Nat.le_trans (Nat.mul_le_mul hn (Nat.mul_le_mul h₁ (Nat.mul_le_mul p.roomH ha)))
    rw [show (17:Nat)=1+(5+(10+1)) by decide,Nat.pow_add p.Z 1,Nat.pow_add p.Z 5,
      Nat.pow_add p.Z 10,Nat.pow_one]
    exact Nat.le_of_eq (by ac_rfl)
  have ht : p.Z ≤ p.Z^17 := by simpa using p.bigger (by decide : 1 ≤ 17)
  have hh := Nat.mul_le_mul_left (p.Z^17) p.wide
  rw [Panel.size,Nat.pow_succ]
  have := p.wide; omega

theorem cells (p : Tile) : Jump.cells p.t ≤ p.Z^2 := by
  rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt p.small)

theorem tape_size (p : Tile) (f : Items) (s : Nat) :
    p.box.listWords (p.mask f s)*p.t ≤
      2*(p.H+p.t)+(p.q.m+zeta p.d*f.n+p.t) := by
  have ht : p.box.pages*p.t ≤ p.H+p.t := by
    rw [Panel.pages,Nat.succ_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  rw [Panel.listWords,Nat.add_mul,Nat.add_mul]
  have := p.count_size f s; omega

end Tile

end RangeMode.Clip
