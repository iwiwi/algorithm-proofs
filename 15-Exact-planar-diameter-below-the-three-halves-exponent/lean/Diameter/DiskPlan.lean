module

public import Diameter.PanelScores

@[expose] public section

/-!
# Geometry and sizes for one disk call
-/

namespace Diameter.Opening

open Planar.QCircuit Names

variable {X Y F U : Type} {G : Layout X Y} {u v : Patch G} {face : Y → F}
  {n h f m j k A : Nat} {o : Origin G} {r : Gallery u face n} {p : u.p.F}
  {δ : o.Point → o.Point → Int} {bonus : Reward o.Point} {ht : X → Nat}
  {a : Sizes}

structure Clear (a : Sizes) (n h f k : Nat) : Prop where
  room : 16*(n+h+f+1) < 2^k
  names : a.R*h ≤ 2^k

structure Costs (o : Origin G) (δ : o.Point → o.Point → Int)
    (bonus : Reward o.Point) (a : Sizes) (ht : X → Nat) (n h : Nat) : Prop where
  metric : Realizes o.original δ
  grade : Graded o a.W ht
  faith : o.Exact
  pos : ∀ x y c, o.original x y c → 0 ≤ c
  bound : ∀ x y, (δ x y).natAbs ≤ a.H
  offset : bonus.Bounds a.H
  high : ∀ d, o.w d ≤ (a.P : Int)
  price : (n+h)*a.P ≤ a.H

abbrev Fits (a : Sizes) (k h N A : Nat) :=
  ∀ m, m ≤ h → ∀ t, t ≤ N → a.Valid k m t A

namespace Panel

variable (S : G.Sphere face n h f) (l : Panel r o p k)

include S in
theorem support (z : Costs o δ bonus a ht n h) (src : U → o.Point) :
    l.Supported a (fun y : Target o r p v => y.val) (bonus.along Target.point)
      (l.globalWeight δ src) ht := by
  refine ⟨z.grade,z.faith,fun x y => ⟨_,(z.metric x y).1⟩,z.high,
    Nat.le_trans (Nat.mul_le_mul_right _ (Gallery.sizes S r l.sectionAt).1) z.price,
    ⟨?_,?_⟩,z.offset.along Target.point,fun y => y.property.1⟩
  · intro x i
    exact (z.metric (src x) (l.source i)).1.nonnegative
      z.pos
  intro x i
  have := z.bound (src x) (l.source i)
  unfold globalWeight
  omega

structure Grid (l : Panel r o p k) (a : Sizes) where
  m : Nat
  j : Nat
  c : Cuts l.sites.b m
  d : Cuts l.sites.b j
  frame : Cuts.Frame c d
  big : Cuts.Aligned l.place a.T c
  small : Cuts.Aligned l.place a.micro d

theorem site_bound : l.sites.b ≤ u.p.h := Nat.le_trans l.sites.bound l.rim.bound

include S in
theorem site_room (room : Clear a n h f k) : l.sites.b < 2^k := by
  have := dart_bound u S.darts
  have := l.site_bound
  have := room.room
  omega

def grid (a : Sizes) (pos : 0 < l.sites.b) (cap : l.sites.b < 2^k) : Meter (Grid l a) :=
  let x := Cuts.split (Cuts.bins l.place a.T) pos cap
  let y := Cuts.split (Cuts.bins l.place a.micro) pos cap
  have big := (Cuts.make l.place a.T pos cap).1
  have small := (Cuts.make l.place a.micro pos cap).1
  ⟨⟨_,_,x.out.c,y.out.c,⟨x.out.d,y.out.d,Cuts.nested big small⟩,big,small⟩,x.work+y.work+5⟩

def gridPrice := Cuts.splitFee l.sites.b k+Cuts.splitFee l.sites.b k+5

theorem grid_cost (a : Sizes) (pos : 0 < l.sites.b) (cap : l.sites.b < 2^k) :
    (l.grid a pos cap).work ≤ l.gridPrice :=
  Nat.add_le_add_right (Nat.add_le_add (Cuts.make l.place a.T pos cap).2
    (Cuts.make l.place a.micro pos cap).2) _

theorem Grid.max (g : l.Grid a) (S : G.Sphere face n h f) : g.m ≤ h :=
  Nat.le_trans g.c.size (Nat.le_trans l.site_bound (dart_bound u S.darts))

include S in
theorem readyGrid (g : l.Grid a) (q : Clear a n h f k) : l.Ready g.m a.R :=
  l.ready S q.room (Nat.le_trans (Nat.mul_le_mul_left _ (g.max l S)) q.names) g.frame.big

end Panel
end Diameter.Opening
