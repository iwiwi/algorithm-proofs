module

public import RangeMode.ClipQuery

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

theorem rescale {A S M H x R : Nat} (ha : 0 < A) (hr : R ≤ 4*A)
    (hh : A*S ≤ M*(A*H+6*x)) :
    R*S ≤ M*(R*H+24*x) := by
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [Nat.mul_left_comm A R]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hh)
  rw [Nat.mul_left_comm R M,Nat.mul_left_comm A M,Nat.mul_add R,Nat.mul_add A,
    Nat.mul_left_comm R A]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  apply Nat.le_trans (Nat.mul_le_mul_right _ hr)
  rw [Nat.mul_assoc 4 A,Nat.mul_left_comm 4 A,← Nat.mul_assoc 4 6]; exact Nat.le_refl _

namespace Tile

def scale (p : Tile) := 2^p.d
def mass (p : Tile) (l r f : Items) :=
  p.m + p.scale*(p.t*p.t + p.q.m + zeta p.d*f.n + p.t*l.trueHits r)

structure Fits (p : Tile) (l r f : Items) : Prop where
  left : l.fits p.toShape
  right : r.fits p.toShape
  other : f.fits p.q
  unique : l.trueHits f ≤ f.n

theorem max_scale (p : Tile) : p.scale ≤ p.t :=
  Nat.pow_le_pow_right (by decide) p.start

theorem first_weight {p : Tile} {l r f : Items} (h : p.Fits l r f) :
    p.scale*zeta p.d*total p.seeds (fun s => p.limit l r f s 0) ≤
      p.seeds*(p.scale*(zeta p.d*f.n)+24*p.m) := by
  have hh : p.scale*zeta p.d ≤ 4*2^(2*p.d) := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (by decide))
    rw [scale,zeta,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold Ladder.half; omega)
  have hv := rescale (Nat.pow_pos (by decide)) hh (Items.many
    (l := l) (p := p.q) h.left.2 h.other p.before)
  rw [Nat.mul_assoc p.scale _ (l.trueHits f)] at hv
  apply Nat.le_trans hv
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ h.unique)) (Nat.mul_le_mul_left _ h.left.1))

theorem ratio {p : Tile} {i : Nat} (hi : i ≤ p.steps) :
    p.scale*zeta (p.d+i)*2^(i/2) ≤ p.scale*(2*p.t) ∧
    p.scale*zeta (p.d+i)*2^(i/2) ≤ 2^(2*(p.d+i)) := by
  have h₁ : zeta (p.d+i)*2^(i/2) ≤ 2^(p.d+i) := by
    rw [zeta,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold Ladder.half; omega)
  rw [Nat.mul_assoc]
  have hv := valid hi
  constructor
  · apply Nat.mul_le_mul_left
    apply Nat.le_trans h₁
    change _ ≤ 2*2^p.r
    rw [← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) hv
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₁)
  rw [scale,← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem later_weight {p : Tile} {l r f : Items} {i : Nat}
    (h : p.Fits l r f) (hi : i+1 ≤ p.steps) :
    p.scale*zeta (p.d+(i+1))*2^((i+1)/2)*
      total p.seeds (fun s => p.limit l r f s (i+1)) ≤
      p.seeds*(2*(p.scale*(p.t*l.trueHits r))+24*p.m) := by
  obtain ⟨ha,hb⟩ := ratio hi
  rw [show 2*(p.d+(i+1))=2+2*(p.d+i) by omega,Nat.pow_add] at hb
  have hv := rescale (Nat.pow_pos (by decide)) hb (Items.rapid h.left h.right (earlier hi))
  apply Nat.le_trans hv
  rw [Nat.mul_left_comm 2 p.scale,← Nat.mul_assoc 2 p.t,← Nat.mul_assoc p.scale]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ ha) _)

end Tile

end RangeMode.Clip
