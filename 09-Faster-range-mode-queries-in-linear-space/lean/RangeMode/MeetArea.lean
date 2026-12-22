module

public import RangeMode.MeetSpace

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Shape

theorem num (p : Shape) (i : Nat) : p.n i ≤ p.Z := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have := p.tall; have := p.high; have := p.large; omega

theorem sizeP (p : Shape) : p.P ≤ p.Z := by
  rw [P,m,← Nat.pow_succ']
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have := p.tall; have := p.high; have := p.large; unfold bits; omega

theorem bigger (p : Shape) {i j : Nat} (h : i ≤ j) : p.Z^i ≤ p.Z^j :=
  Nat.pow_le_pow_right p.zp h

theorem part_bound {p : Shape} {i : Nat} (hi : i < p.depth) :
    p.part i ≤ 4*p.Z^15 := by
  have hd := descriptor (Nat.le_of_lt hi)
  have ht := Nat.le_trans (tab hi) (p.bigger (by decide : 13 ≤ 15))
  have hw : p.width i ≤ p.Z^15 := by
    apply Nat.le_trans (Nat.mul_le_mul (p.num i) hd)
    rw [← Nat.pow_succ']; exact p.bigger (by decide)
  have hh := Nat.mul_le_mul hd (sent (Nat.le_of_lt hi))
  rw [← Nat.pow_add,show (5:Nat)+10=15 by decide] at hh
  unfold part; omega

theorem words_le (p : Shape) : p.words ≤ p.Z^17 := by
  have h : p.depth ≤ p.Z := by
    have := p.large; have := p.tall; have := p.small; unfold depth; omega
  have hp := Nat.le_trans (total_bound (n := p.depth) (f := p.part)
    (fun i hi => part_bound hi)) (Nat.mul_le_mul_right _ h)
  rw [Nat.mul_left_comm p.Z 4,← Nat.pow_succ',show (15:Nat).succ=16 by decide] at hp
  have hu : (p.shape p.depth).cells ≤ p.Z^16 := by
    have ht : 1+(p.shape p.depth).a ≤ p.Z := by
      have := p.slots p.depth; have := p.small
      change 1+p.a p.depth ≤ _; omega
    apply Nat.le_trans (Nat.mul_le_mul (descriptor (Nat.le_refl _)) ht)
    rw [← Nat.pow_succ]; exact p.bigger (by decide)
  have hm : p.Z ≤ p.Z^16 := by simpa using p.bigger (by decide : 1 ≤ 16)
  have hf := p.num 0
  have hg := p.sizeP
  have hx := Nat.mul_le_mul_left (p.Z^16) p.wide
  rw [Nat.pow_succ]
  unfold words layers storage room; omega

theorem seeds_eq (p : Shape) : p.seeds = p.Z^6 := by
  rw [seeds,b,Z,← Nat.pow_mul,show 2*(3*p.t)=p.t*6 by omega]

end Shape

end RangeMode.Meet
