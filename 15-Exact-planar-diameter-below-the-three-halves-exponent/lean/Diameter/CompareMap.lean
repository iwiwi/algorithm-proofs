module

public import Diameter.PanelDiagram

@[expose] public section

/-!
# A simultaneous comparison beside every dart

Keep the old edge. Subdivide a parallel copy on each side, allowing
one threshold on each ordered incidence. The original facial walk
visits twice as many darts and still contains all marked positions.
-/

namespace Diameter.Probe

open Planar.QCircuit Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}

abbrev Node (V D : Type) := V ⊕ D
abbrev Tile (F D : Type) := F ⊕ D

inductive Dart (D : Type) where
  | old (d : D)
  | toX (d : D)
  | toY (d : D)
  | fromX (d : D)
  | fromY (d : D)
  deriving DecidableEq

def index (I : Index D h) : Index (Dart D) (h+(h+h+(h+h))) :=
  (I.sum ((I.sum I).sum (I.sum I))).change
    (fun x => match x with
    | .old d => .inl d
    | .toX d => .inr (.inl (.inl d))
    | .toY d => .inr (.inl (.inr d))
    | .fromX d => .inr (.inr (.inl d))
    | .fromY d => .inr (.inr (.inr d)))
    (fun x => match x with
    | .inl d => .old d
    | .inr (.inl (.inl d)) => .toX d
    | .inr (.inl (.inr d)) => .toY d
    | .inr (.inr (.inl d)) => .fromX d
    | .inr (.inr (.inr d)) => .fromY d)
    (fun x => by cases x <;> rfl)
    (by rintro (d|((d|d)|(d|d))) <;> rfl)

def vertex (A : Layout V D) : Dart D → Node V D
  | .old d | .fromX d => .inl (A.vertex d)
  | .fromY d => .inl (A.End d)
  | .toX d | .toY d => .inr d

def rev (A : Layout V D) : Dart D → Dart D
  | .old d => .old (A.rev d)
  | .toX d => .fromX d
  | .toY d => .fromY d
  | .fromX d => .toX d
  | .fromY d => .toY d

def advance (A : Layout V D) : Dart D → Dart D
  | .old d => .fromY d
  | .fromY d => .toX d
  | .toX d => .old d
  | .fromX d => .toY d
  | .toY d => .fromX (A.next d)

def tile (face : D → F) : Dart D → Tile F D
  | .old d | .fromY d | .toX d => .inr d
  | .fromX d | .toY d => .inl (face d)

def map (A : Layout V D) : Layout (Node V D) (Dart D) :=
  ⟨vertex A,rev A,fun i => advance A (rev A i)⟩

variable (ok : A.Valid face)

include ok

theorem reverse (i : Dart D) : rev A (rev A i) = i := by
  cases i <;> simp [rev,ok.dual]

theorem different (i : Dart D) : rev A i ≠ i := by
  cases i <;> simp [rev,ok.different]

theorem next : (map A).next = advance A := by
  funext i
  change advance A (rev A (rev A i)) = _
  rw [reverse ok]

theorem fixed (i : Dart D) : (map A).vertex ((map A).rot i) = (map A).vertex i := by
  cases i with
  | old d => exact congrArg (fun x => Sum.inl (A.vertex x)) (ok.dual d)
  | fromY d => exact congrArg Sum.inl (Layout.next_vertex ok d)
  | _ => rfl

theorem full (v : Node V D) : ∃ i, (map A).vertex i = v := by
  rcases v with x|d
  · obtain ⟨i,rfl⟩ := ok.stars.full x
    exact ⟨.old i,rfl⟩
  exact ⟨.toX d,rfl⟩

omit ok in
theorem rim {d e : D} (h : Along A.next d e) :
    Along (advance A) (.fromX d) (.fromX e) :=
  Along.lift Dart.fromX (fun _ => .more (.more .refl)) h

theorem tile_orbits : Orbits (map A).next (tile face) := by
  rw [next ok]
  constructor
  · rintro (y|d)
    · obtain ⟨x,rfl⟩ := ok.regions.full y
      exact ⟨.fromX x,rfl⟩
    exact ⟨.old d,rfl⟩
  have fiber (d : D) (x : Dart D) (h : tile face x = .inr d) :
      x = .old d ∨ x = .fromY d ∨ x = .toX d := by
    cases x <;> simp_all only [tile,Sum.inr.injEq,reduceCtorEq] <;> simp_all
  have large (y : F) (x : Dart D) (h : tile face x = .inl y) :
      ∃ d, face d = y ∧ Along (advance A) (.fromX d) x ∧ Along (advance A) x (.fromX d) := by
    cases x with
    | fromX d => exact ⟨d,Sum.inl.inj h,.refl,.refl⟩
    | toY d => exact ⟨d,Sum.inl.inj h,.more .refl,
        (Along.single (advance A) (.toY d)).trans (rim (ok.regions.backward d))⟩
    | _ => contradiction
  intro x y
  constructor
  · intro h
    cases e : tile face y with
    | inr d =>
      exact Fan.triple (x:=.old d) (y:=.fromY d) (z:=.toX d)
        rfl rfl rfl (fiber _ _ (h.trans e)) (fiber _ _ e)
    | inl z =>
      obtain ⟨d,p,_,v⟩ := large _ _ (h.trans e)
      obtain ⟨q,j,u,_⟩ := large _ _ e
      exact v.trans ((rim ((ok.regions.iff ..).mp (p.trans j.symm))).trans u)
  exact Along.invariant (by intro i;cases i <;> first | rfl | exact congrArg Sum.inl (ok.regions.fixed _))

theorem linked : ((map A).mirror (tile face)).Linked := by
  intro P edge
  have swap (d : D) : P (.inr d) = P (.inl (face d)) :=
    propext ⟨edge (.toX d),edge (.fromX d)⟩
  let Q (x : F) := P (.inl x)
  have can (d : D) : Q (face d) → Q (face (A.rev d)) :=
    fun h => Eq.mp (swap _) (edge (.old d) (Eq.mpr (swap _) h))
  let name (t : Tile F D) : F := t.elim id face
  have equal (x : Tile F D) : P x = Q (name x) := by cases x <;> first | rfl | exact swap _
  intro x y
  rw [equal,equal]
  exact ok.mirror.link Q can _ _

omit ok in
def sphere (S : A.Sphere face n h f) (d : D) :
    (map A).Sphere (tile face) (n+h) (h+(h+h+(h+h))) (f+h) :=
  let I := S.vertices.sum S.darts
  let J := index S.darts
  let K := S.faces.sum S.darts
  have e : 2*(n+h+(f+h)) = h+(h+h+(h+h))+4 := by have := S.euler;omega
  ⟨StitchMap.valid I J K (reverse S.toValid) (different S.toValid)
    (tile_orbits S.toValid) (fixed S.toValid) (full S.toValid) (linked S.toValid)
    e (.old d),I,J,K,e⟩

end Diameter.Probe
