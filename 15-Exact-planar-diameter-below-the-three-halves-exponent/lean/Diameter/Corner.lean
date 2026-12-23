module

public import Diameter.ComponentLabels

@[expose] public section

/-!
# Locating a dart in a boundary interval

An old dart directed into a retained vertex belongs to the corner
of the first retained incidence at or after it in the original
rotation. This rule uses occurrences even at a repeated vertex.
-/

namespace Diameter.Opening

open Planar.QCircuit

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {y z : Y} {x : X} {d : u.p.D}

abbrev Outside (u : Patch G) := {x : X // ¬u.inside x}
abbrev Node (u : Patch G) := Outside u ⊕ u.p.D
abbrev Edge (u : Patch G) := Y ⊕ u.p.D
abbrev Cell (u : Patch G) (F : Type) := F ⊕ u.p.F

def project (u : Patch G) : Node u → X
  | .inl x => x.val
  | .inr d => G.vertex (u.dart d)

theorem node_unique {p q : Node u} (no : ¬u.inside (project u p))
    (eq : project u p = project u q) : p = q := by
  cases p with
  | inr d => exact (no (u.belongs d)).elim
  | inl p =>
    cases q with
    | inl q => exact congrArg Sum.inl (Subtype.ext eq)
    | inr d => exact (no (eq.symm ▸ u.belongs d)).elim

structure Atlas (u : Patch G) where
  key : Y → Option u.p.D
  slot : Y → Node u
  found : ∀ y d, key y = some d ↔ u.dart d = y
  loc : ∀ y d, slot y = .inr d ↔ Skip G.rot u.kept y (u.dart d)
  maps : ∀ y, project u (slot y) = G.vertex y

namespace Atlas

variable (a : Atlas u)

theorem direct (d : u.p.D) : a.key (u.dart d) = some d := (a.found _ _).mpr rfl

theorem here (d : u.p.D) : a.slot (u.dart d) = .inr d :=
  (a.loc _ _).mpr (.hit ⟨_,rfl⟩)

theorem absent (e : a.key y = none) : ¬u.kept y := by
  rintro ⟨d,rfl⟩
  rw [a.direct] at e
  contradiction

theorem clear (e : ¬u.kept y) : a.key y = none := by
  cases p : a.key y
  · rfl
  exact (e ⟨_,(a.found ..).mp p⟩).elim

theorem back (S : G.Valid face) (e : a.key y = none) : a.key (G.rev y) = none :=
  a.clear (fun p => a.absent e (by simpa only [S.dual] using u.flip _ p))

theorem spin (S : G.Valid face) (e : a.key y = none) : a.slot (G.rot y) = a.slot y := by
  cases p : a.slot (G.rot y) with
  | inl t =>
    have h : project u (.inl t) = project u (a.slot y) := by
      rw [←p,a.maps,a.maps,S.stars.fixed]
    exact node_unique t.property h
  | inr t =>
    exact ((a.loc y t).mpr (.pass (a.absent e) ((a.loc _ _).mp p))).symm

theorem after (d : u.p.D) : a.slot (G.next (u.dart d)) = .inr (u.p.A.next d) := by
  apply (a.loc ..).mpr
  rw [Layout.next,←u.sits.rev]
  exact u.sits.skip _

def reverse : Edge u → Edge u
  | .inr d => .inl (u.dart d)
  | .inl y => match a.key y with
    | some d => .inr d
    | none => .inl (G.rev y)

def turn : Edge u → Edge u
  | .inr d => .inl (G.next (u.dart d))
  | .inl y => match a.key y with
    | some d => .inr (u.p.region.pre d)
    | none => .inl (G.rot y)

def vertex : Edge u → Node u
  | .inl y => a.slot y
  | .inr d => .inr (u.p.A.next d)

def model : Layout (Node u) (Edge u) := ⟨a.vertex,a.reverse,a.turn⟩

def region (u : Patch G) (face : Y → F) : Edge u → Cell u F
  | .inl y => .inl (face y)
  | .inr d => .inr (u.p.face d)

theorem dual (S : G.Valid face) (e : Edge u) : a.model.rev (a.model.rev e) = e := by
  cases e with
  | inr d => simp [model,reverse,a.direct]
  | inl y =>
    cases p : a.key y with
    | some d =>
      obtain rfl := (a.found ..).mp p
      simp [model,reverse,a.direct]
    | none => simp [model,reverse,p,a.back S p,S.dual]

theorem diff (S : G.Valid face) (e : Edge u) : a.model.rev e ≠ e := by
  cases e with
  | inr d => simp [model,reverse]
  | inl y =>
    cases p : a.key y <;> simp [model,reverse,p,S.different]

theorem next (S : G.Valid face) (y : Y) :
    a.model.next (.inl y) = .inl (G.next y) := by
  cases p : a.key y with
  | none => simp [Layout.next,model,reverse,p,a.back S p,turn]
  | some d =>
    obtain rfl := (a.found ..).mp p
    simp [Layout.next,model,reverse,a.direct,turn]

theorem prior (d : u.p.D) : a.model.next (.inr d) = .inr (u.p.region.pre d) := by
  simp [Layout.next,model,reverse,a.direct,turn]

end Atlas
end Diameter.Opening
