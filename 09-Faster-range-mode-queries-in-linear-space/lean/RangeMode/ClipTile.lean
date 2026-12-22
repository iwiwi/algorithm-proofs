module

public import RangeMode.ClipStream

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

/-- One section, with the AC exponent e on the two long lists
and an independent exponent u on the filter list. -/
structure Tile extends Meet.Shape where
  u : Nat
  d : Nat
  start : d ≤ toShape.r

namespace Tile

def atlas (a : Tile) : Atlas := ⟨a.r,a.large⟩
def q (a : Tile) := a.atlas.index a.u
def H (a : Tile) := 2^(a.q.bits+2*a.d)
def box (a : Tile) : Panel where
  p := a.shape a.d
  q := a.q.send a.d
  H := a.H
  n := a.n a.d
  hp := Nat.pow_pos (by decide)

theorem before (a : Tile) : a.d < a.depth := Nat.lt_succ_of_le a.start
theorem eq (a : Tile) : a.box.U = a.P := a.circuit.span _ (Nat.le_of_lt a.before)
theorem sizeH (a : Tile) : a.H = a.q.m * 2^(2*a.d) := Nat.pow_add _ _ _
theorem smallH (a : Tile) : a.H ≤ a.Z :=
  Nat.pow_le_pow_right (by decide) (a.q.bits_le a.start)

def value (a : Tile) (l : Items) (s j k : Nat) :=
  if a.pos s l.token k ≤ j then a.q.val s l.token a.d k else 0

def goal (a : Tile) (l : Items) (s j : Nat) :=
  let f := a.value l s j
  f (Directory.champion f a.m)

theorem lt (a : Tile) (l : Items) (s i : Nat) :
    a.q.val s l.token a.d i < a.H := hash_bound (a.q.reg a.start) _ _

theorem goal_lt (a : Tile) (l : Items) (s j : Nat) :
    a.goal l s j < a.H := by
  dsimp only [goal,value]
  split
  · exact a.lt ..
  exact a.box.hp

theorem sorted (a : Tile) (l : Items) (s i j : Nat) (h : i ≤ j) :
    a.goal l s i ≤ a.goal l s j := by
  obtain ⟨hh,_⟩ := Directory.champion_spec a.mp (a.value l s i)
  apply Nat.le_trans _ ((Directory.champion_spec a.mp (a.value l s j)).2 _ hh)
  dsimp only [goal,value]
  split <;> rename_i hv
  · rw [ite_eq_left (Nat.le_trans hv h)]; exact Nat.le_refl _
  exact Nat.zero_le _

theorem projection {a : Tile} {k : Nat} (l : Items) (s : Nat) (hk : k < a.m) :
    a.goal l s (a.pos s l.token k) = a.q.val s l.token a.d k := by
  let f := a.value l s (a.pos s l.token k)
  let j := Directory.champion f a.m
  obtain ⟨hj,hb⟩ := Directory.champion_spec a.mp f
  apply Nat.le_antisymm
  · change f j ≤ _
    dsimp only [f,value]
    split
    · rename_i h
      have hu := Shape.order_pos hj hk h
      rcases Nat.eq_or_lt_of_le hu with hu | hu
      · have hx := (Dense.rank_eq hj (a.order s l.token)).2
        change a.which s l.token j = a.which s l.token k at hu
        unfold Shape.which at hu
        rw [hu,(Dense.rank_eq hk _).2] at hx
        rw [hx]; exact Nat.le_refl _
      exact Nat.div_le_div_right (Int.ofNat_le.mp
        (Dense.rank_mono (f := a.order s l.token) hj hk hu))
    exact Nat.zero_le _
  have hh := hb k hk
  change (if a.pos s l.token k ≤ a.pos s l.token k then _ else 0) ≤ a.goal _ _ _ at hh
  rwa [ite_eq_left (Nat.le_refl _)] at hh

def map (a : Tile) (l : Items) (s : Nat) : a.box.Map where
  value := a.goal l s
  live := l.live a.toShape s
  sorted := a.sorted l s
  bound := a.goal_lt l s

def mask (a : Tile) (f : Items) (s : Nat) : Mask := f.find a.q s a.d
def initial (a : Tile) (l f : Items) (s : Nat) :=
  (a.map l s).filter (a.mask f s)

end Tile

end RangeMode.Clip
