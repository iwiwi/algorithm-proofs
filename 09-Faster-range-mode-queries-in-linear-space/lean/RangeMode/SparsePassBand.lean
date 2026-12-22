module

public import RangeMode.SiftResult
public import RangeMode.DenseResult

@[expose] public section

namespace RangeMode.SparsePass
open Probe Packed Thin Digits Deep Fringe Ladder

structure Band where
  a : Ref.Core
  r : Nat
  l : Nat
  e : Nat
  large : 6 ≤ r
  height : r+1 ≤ e
  cap : l ≤ r
  radix : a.b.p.t = 2^r
  size : a.b.p.D = 8*(2^e*a.b.p.t*a.b.p.t)
  reg : Register a.b.p.l a.b.p.t

namespace Band

def t (s : Band) := s.a.b.p.t
def Z (s : Band) := s.a.b.Z
def B (s : Band) := 2^s.e
def D (s : Band) := s.B*s.t
def U (s : Band) := 8*(s.D*2^s.l)
def rounds (s : Band) := s.r-s.l+1
def n (s : Band) (i : Nat) := 8*2^(s.e-i)
def slots (s : Band) (i : Nat) := 2^(s.r-Ladder.half (s.l+i))
def len (s : Band) (i : Nat) := s.l+i+s.l

theorem tp (s : Band) : 0 < s.t := s.a.b.p.ht
theorem bp (s : Band) : 0 < s.B := Nat.pow_pos (by decide)
theorem dp (s : Band) : 0 < s.D := Nat.mul_pos s.bp s.tp
theorem eq (s : Band) : s.t = 2^s.r := s.radix
theorem dim (s : Band) : s.a.b.p.D = 8*(s.D*s.t) := s.size
theorem count (s : Band) : s.rounds ≤ s.e := by have := s.height; unfold rounds; omega

theorem Ul (s : Band) : s.U ≤ s.a.b.p.D := by
  rw [s.dim,U,s.eq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) s.cap))

theorem large_t (s : Band) : 4*s.r+4 ≤ s.t :=
  s.eq ▸ width_slack (by have := s.large; omega)

theorem ns (s : Band) (i : Nat) (hi : i ≤ s.rounds) : s.n i * 2^i = 8*s.B := by
  rw [n,Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel (Nat.le_trans hi s.count)]; rfl

theorem len_le (s : Band) (i : Nat) (hi : i < s.rounds) : s.len i ≤ s.t := by
  have := s.cap; have := s.large_t
  unfold rounds at hi; unfold len; omega

theorem lanes (s : Band) (i : Nat) (hi : i ≤ s.rounds) :
    s.slots i*zeta (s.l+i) = s.t := by
  have := s.cap; have := s.large
  unfold rounds at hi
  rw [slots,zeta,← Nat.pow_add,Nat.sub_add_cancel (by unfold Ladder.half; omega),← s.eq]

theorem pos (s : Band) (i : Nat) : 0 < s.slots i := Nat.pow_pos (by decide)

def shape (s : Band) (i : Nat) : Sift.Format where
  t := s.t
  base := 2^(s.l+i)
  a := s.slots i
  ht := s.tp
  hb := Nat.pow_pos (by decide)
  ha := s.pos i
  slots := by rw [s.eq,slots]; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

def stage (s : Band) (i : Nat) : Sift.Pass where
  p := s.shape i
  q := s.shape (i+1)
  base := 2^(s.len i+1)
  hb := Nat.pow_pos (by decide)
  grow := by
    change s.t*2^(s.l+(i+1)) = s.t*2^(s.l+i)+s.t*2^(s.l+i)
    rw [← Nat.add_assoc,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]
  room := by
    change s.slots i ≤ 2*s.slots (i+1)
    rw [slots,slots,← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by unfold Ladder.half; omega)

theorem span_size (s : Band) {i : Nat} (hi : i ≤ s.rounds) :
    s.n i*(s.shape i).n = s.U := by
  change s.n i*(s.t*2^(s.l+i)) = 8*(s.B*s.t*2^s.l)
  rw [Nat.pow_add]
  conv => rhs; rw [show 8*(s.B*s.t*2^s.l)=8*s.B*s.t*2^s.l by ac_rfl,← s.ns i hi]
  ac_rfl

def circuit (s : Band) : Sift.Circuit where
  depth := s.rounds
  n := s.n
  U := s.U
  shape := s.shape
  z := s.stage
  before := fun _ _ => rfl
  after := fun _ _ => rfl
  step := by
    intro i hi; have := s.count
    rw [n,n,Nat.mul_left_comm 2,← Nat.pow_succ',show (s.e-(i+1)).succ=s.e-i by omega]
  span := fun _ h => s.span_size h

end Band

end RangeMode.SparsePass
