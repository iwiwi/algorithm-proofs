module

public import Diameter.RimRadius

@[expose] public section

/-!
# A triangulated strip outside a disk

The extra darts are named by their triangle incidences. A spoke
and a diagonal can meet at the same vertex. Even a one-block rim
has separate exterior and interior incidences.
-/

namespace Diameter.Fan

open Planar.QCircuit CycleRanks Polygon

variable {V D B F : Type} {A : Layout V D} {face : D → F} {out : F}
  {m b n h f : Nat}

def step (i : Fin m) : Fin m :=
  ⟨roll m i.val,by have := i.isLt; unfold roll; split <;> omega⟩

def prior (i : Fin m) : Fin m := ⟨prev m i.val,prev_lt i.isLt⟩

theorem step_prior (i : Fin m) : step (prior i) = i := by
  apply Fin.ext
  change roll m (prev m _) = _
  unfold roll prev
  split <;> split <;> omega

theorem prior_step (i : Fin m) : prior (step i) = i := by
  apply Fin.ext
  change prev m (roll m _) = _
  unfold roll prev
  split <;> split <;> omega

structure Strip (D B : Type) (m : Nat) where
  edge : B → D
  hit : D → Option B
  move : B → B
  back : B → B
  owner : B → Fin m
  turn : B → Option (Fin m)
  last : Fin m → B

structure Proper (t : Strip D B m) (A : Layout V D) (face : D → F) (out : F) : Prop where
  pos : 0 < m
  rim : ∀ d, face d = out ↔ ∃ x, t.hit d = some x
  key : ∀ d x, t.hit d = some x ↔ t.edge x = d
  next : ∀ x, A.next (t.edge x) = t.edge (t.move x)
  inv : Inverse t.move t.back
  same : ∀ x, t.turn x = none → t.owner (t.move x) = t.owner x
  boundary : ∀ x i, t.turn x = some i →
    t.last i = x ∧ t.owner x = i ∧ t.owner (t.move x) = step i
  endAt : ∀ i, t.turn (t.last i) = some i

inductive Arc (D B : Type) (m : Nat) where
  | old (d : D)
  | mid (x : B)
  | up (x : B)
  | cross (i : Fin m)
  | down (i : Fin m)
  | rim (i : Fin m)
  | forward (i : Fin m)
  deriving DecidableEq

abbrev Node (V : Type) (m : Nat) := V ⊕ Fin m
abbrev Tile (F B : Type) (m : Nat) := F ⊕ (B ⊕ Fin m)

def index (J : Index D h) (K : Index B b) (m : Nat) :
    Index (Arc D B m) (h+(b+b+(m+m+(m+m)))) :=
  (J.sum ((K.sum K).sum (((Index.fin m).sum (Index.fin m)).sum
    ((Index.fin m).sum (Index.fin m))))).change
    (fun d => match d with
      | .old d => .inl d
      | .mid x => .inr (.inl (.inl x))
      | .up x => .inr (.inl (.inr x))
      | .cross i => .inr (.inr (.inl (.inl i)))
      | .down i => .inr (.inr (.inl (.inr i)))
      | .rim i => .inr (.inr (.inr (.inl i)))
      | .forward i => .inr (.inr (.inr (.inr i))))
    (fun d => match d with
      | .inl x => .old x
      | .inr (.inl (.inl x)) => .mid x
      | .inr (.inl (.inr x)) => .up x
      | .inr (.inr (.inl (.inl i))) => .cross i
      | .inr (.inr (.inl (.inr i))) => .down i
      | .inr (.inr (.inr (.inl i))) => .rim i
      | .inr (.inr (.inr (.inr i))) => .forward i)
    (fun d => by cases d <;> rfl)
    (by rintro (d|((x|x)|((i|i)|(i|i)))) <;> rfl)

namespace Strip

variable (t : Strip D B m)

def below (x : B) : Arc D B m :=
  match t.turn (t.back x) with
  | none => .mid (t.back x)
  | some i => .down i

def rev (A : Layout V D) : Arc D B m → Arc D B m
  | .old d => .old (A.rev d)
  | .mid x => match t.turn x with
    | none => .up (t.move x)
    | some i => .cross i
  | .up x => t.below x
  | .cross i => .mid (t.last i)
  | .down i => .up (t.move (t.last i))
  | .rim i => .forward i
  | .forward i => .rim i

def advance (A : Layout V D) : Arc D B m → Arc D B m
  | .old d => match t.hit d with
    | some x => .mid x
    | none => .old (A.next d)
  | .mid x => .up x
  | .up x => .old (t.edge x)
  | .cross i => .down i
  | .down i => .forward i
  | .forward i => .cross i
  | .rim i => .rim (step i)

def head (A : Layout V D) : Arc D B m → Node V m
  | .old d => .inl (A.vertex d)
  | .mid x => .inl (A.vertex (t.edge (t.move x)))
  | .up x => .inr (t.owner x)
  | .cross i => .inr i
  | .down i => .inl (A.vertex (t.edge (t.move (t.last i))))
  | .rim i => .inr i
  | .forward i => .inr (step i)

def label (face : D → F) (out : F) : Arc D B m → Tile F B m
  | .old d => match t.hit d with
    | some x => .inr (.inl x)
    | none => .inl (face d)
  | .mid x => .inr (.inl x)
  | .up x => .inr (.inl x)
  | .cross i | .down i | .forward i => .inr (.inr i)
  | .rim _ => .inl out

def map (A : Layout V D) : Layout (Node V m) (Arc D B m) :=
  ⟨t.head A,t.rev A,fun d => t.advance A (t.rev A d)⟩

end Strip
end Diameter.Fan
