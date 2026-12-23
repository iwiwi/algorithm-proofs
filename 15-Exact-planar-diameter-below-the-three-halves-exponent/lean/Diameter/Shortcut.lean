module

public import Diameter.ReversePaths
public import Diameter.Layer

@[expose] public section

/-!
# Arc data and the recursive search invariant

A shortcut remembers only the original incidences at the two ends
of the walk it represents. Distinct retained arcs still have distinct
last incidences. Loops and parallel arcs need no special handling.
-/

namespace Diameter.Multiple

open Planar.QCircuit

structure Stem (V D : Type) where
  tail : V
  first : D
  cost : Int
  deriving Inhabited, Repr

structure Arc (V D : Type) extends Stem V D where
  head : V
  last : D
  deriving Inhabited, Repr

structure Instance (V D : Type) where
  nodes : List V
  arcs : List (Arc V D)
  deriving Inhabited, Repr

variable {V D : Type} {A : Layout V D} {w : D → Int} {order : D → Nat}
  {P : Paths A w order} {s x y z : V} {a b : Stem V D} {e g : Arc V D} {I : Instance V D}

/-- A chosen path fragment starting at a retained vertex and ending
at x. The recorded initial direction is also the direction to every
later destination on the same chosen path. -/
structure Follows (P : Paths A w order) (s x : V) (a : Stem V D) : Prop where
  pos : 0 < a.cost
  tight : P.dist s x = P.dist s a.tail + a.cost
  path : P.On s a.tail x
  points : ∀ z, P.On s x z → (P.reverse z).pick a.tail = a.first

def Stem.extend (a b : Stem V D) := Stem.mk a.tail a.first (a.cost+b.cost)

def Arc.extend (a : Stem V D) (e : Arc V D) := Arc.mk (a.extend e.toStem) e.head e.last

theorem Follows.extend (l : Follows P s b.tail a) (r : Follows P s x b) :
    Follows P s x (a.extend b) := by
  have := l.pos
  have := r.pos
  have := l.tight
  have := r.tight
  exact ⟨by dsimp [Stem.extend]; omega,by dsimp [Stem.extend]; omega,
    l.path.trans r.path,fun z p => l.points z (r.path.trans p)⟩

theorem Follows.ne (l : Follows P s x a) (p : P.On s x z) : a.tail ≠ z := by
  intro eq
  subst z
  have same := l.path.same .self (Nat.le_antisymm l.path.le p.le)
  have := l.tight
  rw [same] at this
  have := l.pos
  omega

structure ValidArc (P : Paths A w order) (s : V) (e : Arc V D) : Prop where
  pos : 0 < e.cost
  lower : P.dist s e.head ≤ P.dist s e.tail + e.cost
  tied : P.dist s e.head = P.dist s e.tail + e.cost →
    order ((P.tree s).pick e.head) ≤ order e.last

theorem ValidArc.extend (l : Follows P s e.tail a) (r : ValidArc P s e) :
    ValidArc P s (e.extend a) := by
  have := l.tight
  have := l.pos
  have := r.pos
  have := r.lower
  refine ⟨?_,?_,fun t => r.tied ?_⟩ <;> simp only [Arc.extend,Stem.extend] at * <;> omega

structure Chosen (P : Paths A w order) (s x : V) (e : Arc V D) : Prop
    extends Follows P s x e.toStem where
  here : e.head = x
  final : e.last = (P.tree s).pick x

theorem Chosen.extend (l : Follows P s e.tail a) (r : Chosen P s x e) :
    Chosen P s x (e.extend a) :=
  ⟨l.extend r.toFollows,r.here,r.final⟩

structure Simple (I : Instance V D) : Prop where
  distinct : I.nodes.Nodup
  unique : (I.arcs.map Arc.last).Nodup
  here : ∀ e ∈ I.arcs, e.head ∈ I.nodes
  original : ∀ e ∈ I.arcs, A.vertex e.last = e.head

def Present (I : Instance V D) (s x : V) := x = s ∨ x ∈ I.nodes

structure Preserves (P : Paths A w order) (s : V) (I : Instance V D) : Prop where
  apart : s ∉ I.nodes
  good : ∀ e ∈ I.arcs, ValidArc P s e
  reach : ∀ x ∈ I.nodes, ∃ e ∈ I.arcs, Present I s e.tail ∧ Chosen P s x e

theorem map_inj {X Y : Type} {xs : List X} {f : X → Y} {x y : X}
    (nd : (xs.map f).Nodup) (a : x ∈ xs) (b : y ∈ xs)
    (eq : f x = f y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    obtain ⟨miss,ok⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp a with rfl|l <;> rcases List.mem_cons.mp b with rfl|r
    · rfl
    · exact (miss (List.mem_map.mpr ⟨_,r,eq.symm⟩)).elim
    · exact (miss (List.mem_map.mpr ⟨_,l,eq⟩)).elim
    exact ih ok l r

theorem Simple.only (h : Simple (A:=A) I) (a : e ∈ I.arcs) (b : g ∈ I.arcs)
    (eq : e.last = g.last) : e = g := by
  exact map_inj h.unique a b eq

theorem Simple.chosen (h : Simple (A:=A) I) (q : Preserves P s I)
    (m : e ∈ I.arcs) (eq : e.last = (P.tree s).pick e.head) :
    Present I s e.tail ∧ Chosen P s e.head e := by
  obtain ⟨g,l,b,c⟩ := q.reach _ (h.here _ m)
  have same := h.only m l (eq.trans c.final.symm)
  subst g
  exact ⟨b,c⟩

theorem Simple.size (h : Simple (A:=A) I) (q : Preserves P s I) :
    I.nodes.length ≤ I.arcs.length := by
  rw [← List.length_map (f:=Arc.head)]
  apply h.distinct.length_le_of_subset
  intro x m
  obtain ⟨e,y,_,c⟩ := q.reach x m
  exact List.mem_map.mpr ⟨e,y,c.here⟩

end Diameter.Multiple
