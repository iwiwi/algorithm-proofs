module

public import RangeMode.SweepResult
public import RangeMode.FiberWide

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

/-- Dyadic capacities for one pair of local lists. Each has at
most m entries. The layout uses P = 2m positions. -/
structure Shape where
  r : Nat
  e : Nat
  large : 8 ≤ r
  low : r ≤ e
  high : e ≤ 5*r

namespace Shape

def t (p : Shape) := 2^p.r
def Z (p : Shape) := 2^p.t
def b (p : Shape) := 3*p.t
def bits (p : Shape) := p.e+p.r
def m (p : Shape) := 2^p.bits
def P (p : Shape) := 2*p.m
def seeds (p : Shape) := 2^(2*p.b)
def depth (p : Shape) := p.r+1
def n (p : Shape) (i : Nat) := 2^(p.e+1-i)
def a (p : Shape) (i : Nat) := 2^(p.r-Ladder.half i)

theorem tp (p : Shape) : 0 < p.t := Nat.pow_pos (by decide)
theorem mp (p : Shape) : 0 < p.m := Nat.pow_pos (by decide)
theorem zp (p : Shape) : 0 < p.Z := Nat.pow_pos (by decide)
theorem sp (p : Shape) : 0 < p.seeds := Nat.pow_pos (by decide)
theorem tall (p : Shape) : 8*p.r ≤ p.t := Sweep.Params.eight p.large

theorem bits_le (p : Shape) {i : Nat} (hi : i ≤ p.r) : p.bits+2*i ≤ p.t := by
  have := p.high; have := p.tall; unfold bits; omega

theorem reg (p : Shape) {i : Nat} (hi : i ≤ p.r) : p.bits+2*i ≤ p.b :=
  Nat.le_trans (p.bits_le hi) (by unfold b; omega)

theorem nm (p : Shape) {i : Nat} (hi : i ≤ p.depth) : p.n i * 2^i * p.t = p.P := by
  have := p.low; unfold depth at hi
  rw [n,t,P,m,bits,← Nat.pow_add,← Nat.pow_add,← Nat.pow_succ',
    show p.e+1-i+i+p.r=(p.e+p.r).succ by omega]

theorem lanes (p : Shape) {i : Nat} (hi : i ≤ p.depth) : p.a i * zeta i = p.t := by
  have := p.large; unfold depth at hi
  rw [a,zeta,← Nat.pow_add,Nat.sub_add_cancel (by unfold Ladder.half; omega)]; rfl

def shape (p : Shape) (i : Nat) : Sift.Format where
  t := p.t
  base := 2^i
  a := p.a i
  ht := p.tp
  hb := Nat.pow_pos (by decide)
  ha := Nat.pow_pos (by decide)
  slots := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

def stage (p : Shape) (i : Nat) : Sift.Pass where
  p := p.shape i
  q := p.shape (i+1)
  base := 2
  hb := by decide
  grow := by
    change p.t*2^(i+1)=p.t*2^i+p.t*2^i
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]
  room := by
    change p.a i ≤ 2*p.a (i+1)
    rw [a,a,← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by unfold Ladder.half; omega)

def circuit (p : Shape) : Sift.Circuit where
  depth := p.depth
  n := p.n
  U := p.P
  shape := p.shape
  z := p.stage
  before := fun _ _ => rfl
  after := fun _ _ => rfl
  step := by
    intro i hi; have := p.low; unfold depth at hi
    rw [n,n,← Nat.pow_succ',show (p.e+1-(i+1)).succ=p.e+1-i by omega]
  span := by
    intro i hi
    change p.n i*(p.t*2^i)=p.P
    rw [Nat.mul_comm p.t,← Nat.mul_assoc,p.nm hi]

end Shape

end RangeMode.Meet
