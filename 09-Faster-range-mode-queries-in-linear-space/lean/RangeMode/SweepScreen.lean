module

public import RangeMode.SweepTree
public import RangeMode.SparsePassSpace

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

/-- One pass of the packed filter with a fixed chunk width. -/
structure Screen where
  z : Zone
  r : Nat
  large : 6 ≤ r
  radix : z.a.b.p.t = 2^r
  tail : Nat
  tailpos : 0 < tail
  tailfit : z.s*tail ≤ z.a.b.p.t*z.a.b.p.t
  normal : z.flip = false
  aligned : z.limit = z.B
  dim : z.a.b.p.D = z.B*z.a.b.p.t*(z.s^2*tail)
  fit : r*z.s ≤ z.a.b.p.t
  reg : Register z.a.b.p.l z.a.b.p.t

namespace Screen

def a (s : Screen) := s.z.a
def B (s : Screen) := s.z.B
def w (s : Screen) := s.z.s
def t (s : Screen) := s.a.b.p.t
def Z (s : Screen) := s.a.b.Z
def U (s : Screen) := s.a.b.p.D
def rounds (_s : Screen) := 1
def n (s : Screen) (i : Nat) := if i = 0 then 2*s.B else s.B
def len (s : Screen) (_i : Nat) := 4*s.r
def η (s : Screen) := 2*s.t
def rad (s : Screen) := 2^s.η

theorem tp (s : Screen) : 0 < s.t := s.a.b.p.ht
theorem bp (s : Screen) : 0 < s.B := s.z.bp
theorem wp (s : Screen) : 0 < s.w := s.z.hp
theorem ηp (s : Screen) : 0 < s.η := Nat.mul_pos (by decide) s.tp
theorem eq (s : Screen) : s.t = 2^s.r := s.radix
theorem size (s : Screen) : s.U = s.B*s.t*(s.w^2*s.tail) := s.dim
theorem Ul (s : Screen) : s.U ≤ s.a.b.p.D := Nat.le_refl _
theorem large_t (s : Screen) : 4*s.r+4 ≤ s.t :=
  s.eq ▸ width_slack (by have := s.large; omega)
theorem capacity (s : Screen) : s.r*s.w ≤ s.t := s.fit
theorem wt (s : Screen) : s.w ≤ s.t :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (by have := s.large; omega)) s.capacity
theorem len_le (s : Screen) (i : Nat) (_hi : i < s.rounds) : s.len i ≤ s.η := by
  have := s.large_t; unfold len η; omega

theorem quartic (s : Screen) : s.U ≤ s.B*s.t^4 := by
  rw [s.size,show s.t^4=s.t*s.t^3 from Nat.pow_succ',← Nat.mul_assoc s.B s.t (s.t^3)]
  rw [show s.t^3=s.t*s.t^2 from Nat.pow_succ',Nat.pow_two,Nat.pow_two,Nat.mul_assoc s.w s.w]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul s.wt s.tailfit)

def shape (s : Screen) (i : Nat) : Sift.Format where
  t := s.w
  base := 2^(s.r-1+i)*(s.w*s.tail)
  a := s.w
  ht := s.wp
  hb := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos s.wp s.tailpos)
  ha := s.wp
  slots := Nat.le_refl _

def stage (s : Screen) (i : Nat) : Sift.Pass where
  p := s.shape i
  q := s.shape (i+1)
  base := 2^(s.len i+1)
  hb := Nat.pow_pos (by decide)
  grow := by
    change s.w*(2^(s.r-1+(i+1))*(s.w*s.tail)) = s.w*(2^(s.r-1+i)*(s.w*s.tail))+s.w*(2^(s.r-1+i)*(s.w*s.tail))
    rw [← Nat.add_assoc,Nat.pow_succ,← Nat.two_mul]; ac_rfl
  room := by change s.w ≤ 2*s.w; omega

theorem span_size (s : Screen) {i : Nat} (hi : i ≤ s.rounds) :
    s.n i*(s.shape i).n = s.U := by
  change s.n i*(s.w*(2^(s.r-1+i)*(s.w*s.tail))) = s.U
  rw [s.size,s.eq,Nat.pow_two s.w]
  have hr := s.large
  unfold rounds at hi
  have hm : s.n i*2^(s.r-1+i) = s.B*2^s.r := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [n,ite_eq_left rfl,Nat.add_zero,Nat.mul_comm 2, Nat.mul_assoc,← Nat.pow_succ',
        show (s.r-1).succ=s.r by omega]
    · rw [n,ite_eq_right (by decide),show s.r-1+1=s.r by omega]
  rw [← hm]; ac_rfl

def circuit (s : Screen) : Sift.Circuit where
  depth := s.rounds
  n := s.n
  U := s.U
  shape := s.shape
  z := s.stage
  before := fun _ _ => rfl
  after := fun _ _ => rfl
  step := by intro i hi; unfold rounds at hi; rw [show i=0 by omega]; rfl
  span := fun _ h => s.span_size h

end Screen

end RangeMode.Sweep
