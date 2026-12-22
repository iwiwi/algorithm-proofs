module

public import RangeMode.RunPotential

@[expose] public section

/-! A level can use different partitions for different coordinates.
After the last real block, constant dummy endpoints are harmless. -/
namespace RangeMode.Run
open Probe

structure Axis where
  first : Nat → Nat
  last : Nat → Nat
  valid : ∀ i, first i ≤ last i
  order : ∀ i, last i ≤ first (i+1)

structure Rising (x : Nat → Nat) (r : Nat) : Prop where
  monotone : ∀ i j, i ≤ j → x i ≤ x j
  above : ∀ i, x i ≤ x 0+r

def Axis.delta (a : Axis) (x : Nat → Nat) (i : Nat) := x (a.last i) - x (a.first i)

theorem Axis.telescope (a : Axis) {x : Nat → Nat} {r : Nat} (h : Rising x r) (p : Nat) :
    total p (a.delta x) + x 0 ≤ x (a.first p) := by
  induction p with
  | zero => rw [total,Nat.zero_add]; exact h.monotone _ _ (Nat.zero_le _)
  | succ p ih =>
    have h1 := h.monotone _ _ (a.valid p)
    have h2 := h.monotone _ _ (a.order p)
    rw [total,delta]; omega

theorem Axis.cost (a : Axis) {x : Nat → Nat} {r : Nat} (h : Rising x r) (p : Nat) :
    total p (a.delta x) ≤ r := by
  have h1 := a.telescope h p
  have h2 := h.above (a.first p)
  omega

structure Grid where
  X : Nat → Nat
  Y : Nat → Nat
  C : Nat → Nat → Nat
  I : Axis
  J : Axis

structure Smooth (g : Grid) (U V R : Nat) : Prop where
  left : Rising g.X U
  right : Rising g.Y V
  down : ∀ j, Rising (fun i => g.C i j) R
  across : ∀ i, Rising (g.C i) R

namespace Grid

def low (g : Grid) (i j : Nat) : Int :=
  (g.X (g.I.first i) : Int) + g.Y (g.J.first j) - g.C (g.I.last i) (g.J.last j)

def high (g : Grid) (i j : Nat) : Int :=
  (g.X (g.I.last i) : Int) + g.Y (g.J.last j) - g.C (g.I.first i) (g.J.first j)

def err (g : Grid) (u v : Nat) : Int := (g.X u : Int) + g.Y v - g.C u v

def interval (g : Grid) (i j : Nat) : Interval :=
  ⟨g.low i j,(g.high i j - g.low i j + 1).toNat⟩

def dx (g : Grid) (i j : Nat) :=
  g.I.delta (fun u => g.C u (g.J.last j)) i

def dy (g : Grid) (i j : Nat) :=
  g.J.delta (g.C (g.I.first i)) j

theorem contains {g : Grid} {U V R i j u v : Nat} (h : Smooth g U V R)
    (hi : g.I.first i ≤ u) (hi' : u ≤ g.I.last i)
    (hj : g.J.first j ≤ v) (hj' : v ≤ g.J.last j) :
    g.low i j ≤ g.err u v ∧ g.err u v ≤ g.high i j := by
  have h1 := h.left.monotone _ _ hi
  have h2 := h.left.monotone _ _ hi'
  have h3 := h.right.monotone _ _ hj
  have h4 := h.right.monotone _ _ hj'
  have h5 := (h.down v).monotone _ _ hi
  have h6 := (h.down v).monotone _ _ hi'
  have h7 := (h.across (g.I.first i)).monotone _ _ hj
  have h8 := (h.across (g.I.last i)).monotone _ _ hj'
  dsimp only [low,high,err] at *; omega

theorem interval_hi {g : Grid} {U V R : Nat} (h : Smooth g U V R) (i j : Nat) :
    (g.interval i j).hi = g.high i j := by
  have := contains h (Nat.le_refl _) (g.I.valid i) (Nat.le_refl _) (g.J.valid j)
  dsimp only [interval,Interval.hi]; omega

theorem length {g : Grid} {U V R : Nat} (h : Smooth g U V R) (i j : Nat) :
    (g.interval i j).len = g.I.delta g.X i + g.J.delta g.Y j + g.dx i j + g.dy i j + 1 := by
  have h1 := h.left.monotone _ _ (g.I.valid i)
  have h2 := h.right.monotone _ _ (g.J.valid j)
  have h3 := (h.down (g.J.last j)).monotone _ _ (g.I.valid i)
  have h4 := (h.across (g.I.first i)).monotone _ _ (g.J.valid j)
  dsimp only [interval,low,high,dx,dy,Axis.delta] at *; omega

end Grid
end RangeMode.Run
