module
public import Reach.FoldEdits

@[expose] public section

/-! A certificate of local edits to sphere maps. Intermediate
atlases are discarded before doing any controller work. -/
namespace Reach.Pairs
open Thirds Tape Flux Ports Naming Model
variable {n k i : Nat} {X Y Z : Graph n} {a : Atlas X} {b : Atlas Y} {D R : PredV Nat}
  {V E : Type} {g h : Group n V E} {G H A F : List (Group n V E)}
  {c d : Component n}

inductive PlaneSteps : {X Y : Graph n} → Atlas X → Atlas Y → Nat → Prop where
  | keep {X Y : Graph n} {a : Atlas X} {b : Atlas Y} (same : a.groups = b.groups) :
      PlaneSteps a b 0
  | insert {X Y : Graph n} {a : Atlas X} {b : Atlas Y} {h e}
      (z : Join a.groups b.groups h e) : PlaneSteps a b 6
  | erase {X Y : Graph n} {a : Atlas X} {b : Atlas Y} {h e}
      (z : Join a.groups b.groups h e) : PlaneSteps b a 6
  | toggle {X Y : Graph n} {a : Atlas X} {b : Atlas Y} {g h}
      (z : Replace a.groups b.groups g h) (u : g.c.ports → h.c.ports) (e : g.c.E)
      (labels : ∀ x, g.c.a x = h.c.a (u x)) (onto : ∀ y, ∃ x, u x = y)
      (mate : ∀ x, u (twin x) = twin (u x))
      (flags : ∀ x, x.1 ≠ e → g.c.M x = h.c.M (u x))
      (same : ∀ x, h.c.f.r (u x) = u (g.c.f.r x)) : PlaneSteps a b 3
  | flip {X Y : Graph n} {a : Atlas X} {b : Atlas Y} {g h}
      (z : Replace a.groups b.groups g h) (u : g.c.ports → h.c.ports)
      (turn : Signal g.c.ports) (s : g.c.ports → g.c.ports)
      (W : List (Wedge g.c.f.r s turn))
      (labels : ∀ x, g.c.a x = h.c.a (u x)) (onto : ∀ y, ∃ x, u x = y)
      (mate : ∀ x, u (twin x) = twin (u x))
      (flags : ∀ x, g.c.M x = h.c.M (u x))
      (pair : ∀ x, turn x = turn (twin x))
      (conjugate : ∀ x, h.c.f.r (u x) = u (s x)) (cover : coversWedges g.c.f.r s turn W) :
      PlaneSteps a b (2*W.length+1)
  | chain {X Y Z : Graph n} {a : Atlas X} {b : Atlas Y} {c : Atlas Z} {i k}
      (l : PlaneSteps a b i) (r : PlaneSteps b c k) : PlaneSteps a c (i+k)

theorem PlaneSteps.budget (z : PlaneSteps a b k) : deltaCost a b k := by
  induction z with
  | @keep X Y a b eq => unfold deltaCost; rw [← eq]; exact no_change a
  | insert h => exact (adjacency h).1
  | erase h => exact (adjacency h).2
  | toggle z u e l h m f s => exact direction_change z u e l h m f s
  | flip z u t s w l o m f p c b => exact flip_cost z u t s w l o m f p c b
  | chain _ _ l r => exact l.fold r

end Reach.Pairs
