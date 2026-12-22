module

public import RangeMode.SubsetMemory

@[expose] public section

namespace RangeMode.Subset
open Probe Packed Thin Digits Deep

structure Grid where
  p : Gate.Plan
  s : Shape
  u : Nat
  q : Nat
  positive : 0 < u
  blocks : 0 < q
  eqQ : q*u = p.b.Q
  eqA : s.A = p.b.p.A
  eqT : s.t = p.b.p.t
  spare : s.pad+s.D ≤ p.b.Q

namespace Grid

def home (g : Grid) (i : Nat) := min (g.q-1) ((if g.p.side then i-1 else i)/g.u)
def active (g : Grid) (P : Prefixes) (b : Nat) : Mask :=
  fun k => decide (0 < score P (b*g.u) ((b+1)*g.u) k)
def select (g : Grid) (P : Prefixes) (i : Nat) := g.active P (g.home i)
def design (g : Grid) (P : Prefixes) : Gate.Menus := fun i => g.s.entry (g.select P i)

def count (g : Grid) := g.q*g.s.length
def first (g : Grid) (P : Prefixes) : Mem := pack g.s.length fun b => g.s.write (g.active P b)
def block (g : Grid) (m : Mem) (i : Nat) := view m (g.home i*g.s.length)
def lists (g : Grid) (tab m : Mem) (P : Prefixes) : Gate.Menus :=
  fun i => g.s.read tab (g.block m i) (g.select P i)
def codes (g : Grid) (m : Mem) : Book := fun i => Shape.code (g.block m i)

theorem home_lt (g : Grid) (i : Nat) : g.home i < g.q := by
  have := g.blocks; unfold home; omega

theorem home_eq {g : Grid} {i : Nat} (hi : i < g.p.b.Q) :
    g.home i = (if g.p.side then i-1 else i)/g.u := by
  have hh : (if g.p.side then i-1 else i)/g.u < g.q := by
    apply (Nat.div_lt_iff_lt_mul g.positive).mpr
    rw [g.eqQ]; split <;> omega
  exact Nat.min_eq_right (by omega)

theorem eqD (g : Grid) : g.s.D = g.p.b.p.D := by rw [Shape.D,g.eqA,g.eqT]; rfl

theorem block_ok {g : Grid} {P : Prefixes} {m : Mem}
    (hm : Agrees g.count m (g.first P)) (i : Nat) :
    Agrees g.s.length (g.block m i) (g.s.write (g.select P i)) :=
  pack_at hm (g.home_lt i)

theorem lists_ok {g : Grid} {P : Prefixes} {m tab : Mem}
    (ht : Agrees g.s.tableSize tab g.s.table) (hm : Agrees g.count m (g.first P)) :
    g.lists tab m P = g.design P := by
  funext i
  exact Shape.read_eq ht (block_ok hm i)

def atlas (g : Grid) (P : Prefixes) : Book := fun i k =>
  g.p.b.quotient P i (g.s.token (k/g.s.t) (k%g.s.t))

structure Ready (g : Grid) (P : Prefixes) : Prop where
  wide : 2*g.p.b.M ≤ g.p.b.R
  mono : ∀ k i j, i ≤ j → P k i ≤ P k j
  bound : ∀ k i, P k i < 2^g.p.b.p.l
  pad : ∀ k i, g.s.pad ≤ k → P k i = 0
  room : ∀ b, g.s.Fits (g.active P b)

theorem projection {g : Grid} {P : Prefixes} (h : g.Ready P) (i j : Nat)
    {k : Nat} (hk : k < g.s.D) :
    g.p.b.quotient ((g.design P i).restrict P) j k =
      g.p.b.quotient P j (g.s.laneID (g.select P i) k) := by
  have ee : (g.design P i).key k = g.s.key (g.select P i) k := Shape.entry_key _ hk
  unfold Frame.quotient Gate.Menu.restrict
  rw [ee,Shape.key]
  dsimp only
  split
  · rfl
  · rename_i he
    have hx := (g.s.lane_range (g.select P i) k).resolve_left he
    rw [hx,h.pad _ _ (Nat.le_add_right _ _),h.pad _ _ (Nat.le_refl _)]

end Grid

end RangeMode.Subset
