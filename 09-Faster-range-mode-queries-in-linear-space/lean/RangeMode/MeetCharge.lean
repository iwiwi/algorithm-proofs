module

public import RangeMode.MeetTile

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Shape

def upper (p : Shape) (l r : Items) (s : Nat) : Nat → Nat
  | 0 => p.P
  | i+1 => l.hits r p s i

def price (p : Shape) (l r : Items) (s i : Nat) :=
  3*p.n i*p.t + zeta i*p.upper l r s i

/-- Charges in units of 1/t of an operation. -/
def quote (p : Shape) (l r : Items) (s : Nat) :=
  8*p.m + total (p.depth+1) (p.price l r s) + p.t*l.hits r p s p.r

theorem cap {p : Shape} {l r : Items} {s i : Nat} (hl : l.fits p) (hi : i ≤ p.depth) :
    weight p.P ((l.input r p s).keep i) ≤ p.upper l r s i := by
  cases i with
  | zero => exact Subset.weight_bound ..
  | succ i => exact Items.kept s hl hi

theorem step_cost {p : Shape} {l r : Items} {s i : Nat} {a b : Mem}
    (ha : Agrees p.words a (p.write l s)) (hb : Agrees p.words b (p.write r s))
    (hl : l.fits p) (hi : i ≤ p.depth) :
    p.t * p.circuit.liveWords (p.wires a b) (p.start a).val i ≤ p.price l r s i := by
  have h := Sift.size_bound (p.circuit.exec_ok (link ha hb) (start_ok ha).1 hi)
  rw [p.circuit.span _ hi] at h
  change p.circuit.liveWords _ _ _ * p.a i ≤ 3*p.n i*p.a i + _ at h
  have hh := Nat.mul_le_mul_right (zeta i) (Nat.le_trans h (Nat.add_le_add_left (cap hl hi) _))
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,p.lanes hi,Nat.mul_comm _ (zeta i)] at hh
  rw [Nat.mul_comm]
  exact hh

theorem flat (p : Shape) : (1+p.depth+p.room)*p.t ≤ 11*p.m := by
  have ht : 1+p.depth ≤ p.t := by
    have := p.tall; have := p.large; unfold depth; omega
  have h : p.t*p.t ≤ p.m := by
    rw [t,m,bits,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right p.low _)
  have hn : p.n 0 * p.t = 2*p.m := by
    simpa only [Nat.pow_zero,Nat.mul_one] using! p.nm (Nat.zero_le p.depth)
  have := Nat.le_trans (Nat.mul_le_mul_right p.t ht) h
  rw [Nat.add_mul,room,Nat.mul_assoc 4,hn]
  omega

end Shape

end RangeMode.Meet
