module

public import RangeMode.SubsetNth

@[expose] public section

namespace RangeMode.Subset
open Probe Packed Thin Digits Deep

/-- b chunks of t*base positions, A pieces of t lanes, of which
the first a can be occupied. The same table serves all menus. -/
structure Shape where
  t : Nat
  base : Nat
  a : Nat
  b : Nat
  A : Nat
  pad : Nat
  ht : 0 < t
  hb : 0 < base
  ha : 0 < a
  slots : a ≤ t
  room : b*(t*base) ≤ pad

namespace Shape

def n (p : Shape) := p.t*p.base
def U (p : Shape) := p.b*p.n
def D (p : Shape) := p.A*p.t
def low (p : Shape) := p.base^p.a
def patterns (p : Shape) := 2^(2*p.t)*p.low
def C (p : Shape) := (p.b+1)*p.patterns

theorem np (p : Shape) : 0 < p.n := Nat.mul_pos p.ht p.hb
theorem lp (p : Shape) : 0 < p.low := Nat.pow_pos p.hb
theorem pp (p : Shape) : 0 < p.patterns := Nat.mul_pos (Nat.pow_pos (by decide)) p.lp
theorem cp (p : Shape) : 0 < p.C := Nat.mul_pos (Nat.zero_lt_succ _) p.pp

def part (p : Shape) (S : Mask) (g : Nat) : Mask := fun i => S (pair p.n g i)
def item (p : Shape) (S : Mask) (g h : Nat) :=
  fun x => nth p.n (p.part S g) (pair p.a h x)
def high (p : Shape) (S : Mask) (g h : Nat) := fun x => p.item S g h x / p.base
def rest (p : Shape) (S : Mask) (g h : Nat) := fun x => p.item S g h x % p.base
def pattern (p : Shape) (S : Mask) (g h : Nat) :=
  pair p.low (Unary.chunk p.t (p.high S g h) (2*p.t) 0)
    (encode p.base p.a (p.rest S g h))

def unpack (p : Shape) (v x : Nat) : Nat :=
  if x < p.a then min p.n (Contour.selectVal p.t (v/p.low) x*p.base+lane p.base (v%p.low) x)
  else p.n

theorem hi_row (p : Shape) (S : Mask) (g h : Nat) : Unary.Row p.t (p.high S g h) := by
  refine ⟨fun i j hij _ => Nat.div_le_div_right
    (nth_mono _ _ (Nat.add_le_add_left hij (h*p.a))),?_⟩
  intro i _
  have hh : p.item S g h i ≤ p.t*p.base := nth_le _ _ _
  change p.item S g h i / p.base ≤ p.t
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self _ _) hh) p.hb

theorem rest_lt (p : Shape) (S : Mask) (g h i : Nat) : p.rest S g h i < p.base :=
  Nat.mod_lt _ p.hb

theorem pattern_lt (p : Shape) (S : Mask) (g h : Nat) : p.pattern S g h < p.patterns :=
  pair_lt (Unary.chunk_lt ..) (encode_lt (fun i _ => p.rest_lt S g h i))

theorem unpack_le (p : Shape) (v x : Nat) : p.unpack v x ≤ p.n := by unfold unpack; split <;> omega

theorem unpack_at {p : Shape} (S : Mask) (g h : Nat) {x : Nat} (hx : x < p.a) :
    p.unpack (p.pattern S g h) x = p.item S g h x := by
  have he : encode p.base p.a (p.rest S g h) < p.low := encode_lt (fun i _ => p.rest_lt S g h i)
  rw [unpack,ite_eq_left hx,pattern,pair_fst he,pair_snd he,
    Contour.selectVal_ok (p.hi_row S g h) (Nat.lt_of_lt_of_le hx p.slots),
    read_lane (fun i _ => p.rest_lt S g h i) hx,high,rest,Nat.div_add_mod']
  exact Nat.min_eq_right (nth_le _ _ _)

def tableSize (p : Shape) := p.patterns*p.t
def table (p : Shape) : Mem := pack p.t (fun v x => p.unpack v x)
def get (p : Shape) (m : Mem) (v x : Nat) := (m (pair p.t v x)).toNat

theorem get_at {p : Shape} {m : Mem} (hm : Agrees p.tableSize m p.table)
    {v x : Nat} (hv : v < p.patterns) (hx : x < p.t) :
    p.get m v x = p.unpack v x :=
  (congrArg Int.toNat (pack_at hm hv _ hx)).trans (Int.toNat_natCast _)

end Shape

end RangeMode.Subset
