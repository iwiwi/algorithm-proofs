module

public import Diameter.Shortcut

@[expose] public section

/-!
# The contraction decision

At a child of a split use the rotation there. Farther along a
common suffix the bit does not change. It is computed in one pass
over decreasing endpoint distances, processing the tail first.
-/

namespace Diameter.Multiple

open Planar.QCircuit PathOrder Climb

structure Slot (V D : Type) where
  left : D
  right : D
  stem : Option (Stem V D)
  deriving Inhabited, Repr

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {w : D → Int} {order ord : D → Nat} {P : Paths A w order} {I : Instance V D}
  {n h f m l r i : Nat} {L : A.Listing face m}
  {x y z : V} {e g : Arc V D} {p : Slot V D}

structure Slice (P : Paths A w order) (I : Instance V D) (L : A.Listing face m)
    (l r : Nat) : Prop where
  span : l < r
  bound : r < m
  sep : L.point l ≠ L.point r
  simple : Simple (A:=A) I
  live : ∀ i, l ≤ i → i ≤ r → Preserves P (L.point i) I

theorem Slice.low (q : Slice P I L l r) : Preserves P (L.point l) I :=
  q.live l (Nat.le_refl _) (Nat.le_of_lt q.span)

theorem Slice.high (q : Slice P I L l r) : Preserves P (L.point r) I :=
  q.live r (Nat.le_of_lt q.span) (Nat.le_refl _)

theorem Slice.ne (q : Slice P I L l r) (u : x ∈ I.nodes) (a : l ≤ i) (b : i ≤ r) :
    x ≠ L.point i := fun eq => (q.live i a b).apart (eq ▸ u)

noncomputable def place (P : Paths A w order) (L : A.Listing face m) (z : V) (i : Nat) :=
  rank (P.reverse z) ((P.reverse z).pick z) (L.atD i)

theorem base (P : Paths A w order) (z : V) :
    A.vertex ((P.reverse z).pick z) = (P.reverse z).root := (P.reverse z).origin z

theorem Slice.branch (q : Slice P I L l r) (u : x ∈ I.nodes) (a : l ≤ i) (b : i ≤ r)
    (onPath : P.On (L.point i) x z) :
    Branch (P.reverse z) x ((P.tree (L.point i)).pick x) (L.atD i) :=
  P.branch (q.ne u a b) onPath rfl

theorem Slice.middle (q : Slice P I L l r) (S : A.Sphere face n h f)
    (u : x ∈ I.nodes) (same : (P.tree (L.point l)).pick x = (P.tree (L.point r)).pick x)
    (forward : place P L x l < place P L x r) (a : l ≤ i) (b : i ≤ r) :
    (P.tree (L.point i)).pick x = (P.tree (L.point l)).pick x := by
  by_cases left : i = l
  · rw [left]
  by_cases right : i = r
  · rw [right,same]
  have yl := q.branch u (i:=l) (by omega) (by omega) .self
  have yr := q.branch u (i:=r) (by omega) (by omega) .self
  rw [←same] at yr
  exact locks S (base _ _) yl yr (q.branch u a b .self)
    (outer_cyclic S L _ _ (by omega) (by omega) q.bound) forward

def Fixed (P : Paths A w order) (L : A.Listing face m) (l r : Nat)
    (x : V) (t : Stem V D) :=
  ∀ i, l ≤ i → i ≤ r → Follows P (L.point i) x t

structure Correct (P : Paths A w order) (L : A.Listing face m)
    (l r : Nat) (x : V) (p : Slot V D) : Prop where
  low : p.left = (P.tree (L.point l)).pick x
  high : p.right = (P.tree (L.point r)).pick x
  shared : p.stem.isSome → p.left = p.right
  direction : p.left = p.right → ∀ z, P.On (L.point l) x z → P.On (L.point r) x z →
    (p.stem.isSome ↔ place P L z l < place P L z r)
  chosen : ∀ t, p.stem = some t → Fixed P L l r x t

theorem Correct.frozen (q : Slice P I L l r) (S : A.Sphere face n h f)
    (u : x ∈ I.nodes) (ok : Correct P L l r x p)
    (lock : p.stem.isSome) (a : l ≤ i) (b : i ≤ r) :
    p.left = (P.tree (L.point i)).pick x := by
  have same := ok.shared lock
  have hit := (ok.direction same _ .self .self).mp lock
  have eq := q.middle S u (ok.low.symm.trans (same.trans ok.high)) hit a b
  exact ok.low.trans eq.symm

theorem Slice.combine (q : Slice P I L l r) (u : e ∈ I.arcs) (v : g ∈ I.arcs)
    (a : Chosen P (L.point l) x e) (b : Chosen P (L.point r) x g)
    (eq : e.last = g.last) : e = g ∧ e.tail ∈ I.nodes := by
  have id := q.simple.only u v eq
  subst g
  have lo := (q.simple.chosen q.low u (by rw [a.here,a.final])).1
  have hi := (q.simple.chosen q.high u (by rw [b.here,b.final])).1
  exact ⟨rfl,lo.elim (fun le => hi.resolve_left (fun he => q.sep (le.symm.trans he))) id⟩

variable [DecidableEq D]

def agrees (ord : D → Nat) (a : Stem V D) (p : Slot V D) : Bool :=
  if p.left = p.right then p.stem.isSome else
    decide (cyc (ord a.first) (ord p.left) (ord p.right))

def attach (a : Stem V D) (p : Slot V D) : Stem V D :=
  match p.stem with
  | none => a
  | some t => t.extend a

def tag (ord : D → Nat) (e : Arc V D) (p : Slot V D) : Slot V D :=
  ⟨e.last,e.last,if agrees ord e.toStem p then some (attach e.toStem p) else none⟩

theorem Slice.turn (q : Slice P I L l r) (S : A.Sphere face n h f)
    (ω : Numbered A ord) (mem : e.tail ∈ I.nodes)
    (a : Chosen P (L.point l) x e) (b : Chosen P (L.point r) x e)
    (ok : Correct P L l r e.tail p)
    (c : P.On (L.point l) x z) (d : P.On (L.point r) x z) :
    agrees ord e.toStem p ↔ place P L z l < place P L z r := by
  have lz := a.path.trans c
  have rz := b.path.trans d
  unfold agrees
  split
  next eq => exact ok.direction eq _ lz rz
  next diff =>
    rw [decide_eq_true_eq,ok.low,ok.high,←a.points _ c]
    exact split_test S (base _ _) ω
      (q.branch mem (by omega) (Nat.le_of_lt q.span) lz)
      (q.branch mem (Nat.le_of_lt q.span) (by omega) rz)
      (by rwa [←ok.low,←ok.high]) (a.toFollows.ne c)

end Diameter.Multiple
