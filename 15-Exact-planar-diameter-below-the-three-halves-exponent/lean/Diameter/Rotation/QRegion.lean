module

public import Diameter.Rotation.QEuler
public import Diameter.Rotation.QSeparator

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

/-! A loopless connected plane piece with designated holes. Natural
    faces are triangular. Hole corners are individual occurrences. -/
namespace Planar.QCircuit.Layout
open Planar.Target
open scoped Classical

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}

structure Region (A : Layout V D) (face : D → F) where
  ok : A.Valid face
  loopless : A.Loopless
  hole : F → Prop
  natural : ∀ d, ¬hole (face d) → A.next (A.next (A.next d)) = d
  pre : D → D
  inv : Inverse A.next pre
  /-- If supplied, number the corners for deterministic voting. -/
  stamp : Option (D → Nat) := none

noncomputable def beginRegion (G : A.Sphere face n h f) (l : A.Loopless) (t : A.Tri) : A.Region face :=
  ⟨G.toValid,l,fun _ => False,fun d _ => t d,G.darts.pre A.next,G.darts.pre_ok G.regions,none⟩

namespace Region

variable (R : A.Region face)

def port (d : D) := R.hole (face d)

def mark (x : V) := ∃ d, A.vertex d = x ∧ R.port d

abbrev Hole := {x // R.hole x}
abbrev Port := {d // R.port d}
abbrev Assigned := {y // ¬R.hole y}
abbrev Hub := V ⊕ R.Hole
abbrev Tile := R.Assigned ⊕ R.Port

theorem mark_deg : ∀ p : R.Port, R.mark (A.vertex p.val) :=
  fun p => ⟨_,rfl,p.property⟩

theorem pre_same (d) : face (R.pre d) = face d := by
  have h := R.ok.regions.fixed (R.pre d)
  rwa [R.inv.right,eq_comm] at h

theorem forward (d) : R.port (A.next d) ↔ R.port d := by unfold port; rw [R.ok.regions.fixed]

theorem back (d) : R.port (R.pre d) ↔ R.port d := by unfold port; rw [R.pre_same]

def later (p : R.Port) : R.Port := ⟨A.next p.val,(R.forward _).mpr p.property⟩

def earlier (p : R.Port) : R.Port := ⟨R.pre p.val,(R.back _).mpr p.property⟩

theorem after (p : R.Port) : R.later (R.earlier p) = p := Subtype.ext (R.inv.right _)

theorem before (p : R.Port) : R.earlier (R.later p) = p := Subtype.ext (R.inv.left _)

def mouth (p : R.Port) : R.Hole := ⟨face p.val,p.property⟩

theorem prior (p : R.Port) : R.mouth (R.earlier p) = R.mouth p := Subtype.ext (R.pre_same _)

inductive Ray (R : A.Region face)
  | edge (d : D)
  | up (p : R.Port)
  | down (p : R.Port)

open Ray

noncomputable def vertices (G : A.Sphere face n h f) : Index R.Hub (n+G.faces.count R.hole) :=
  G.vertices.sum (G.faces.subtype R.hole)

noncomputable def rays (G : A.Sphere face n h f) :
    Index R.Ray (h+(G.darts.count R.port+G.darts.count R.port)) :=
  let I := G.darts.subtype R.port
  (G.darts.sum (I.sum I)).change
    (fun r => match r with
      | edge d => .inl d
      | up p => .inr (.inl p)
      | down p => .inr (.inr p))
    (fun p => match p with
      | .inl d => edge d
      | .inr (.inl p) => up p
      | .inr (.inr p) => down p)
    (by intro d; cases d <;> rfl)
    (by rintro (d|p|p) <;> rfl)

noncomputable def tiles (G : A.Sphere face n h f) :
    Index R.Tile (G.faces.count (Neg R.hole)+G.darts.count R.port) :=
  (G.faces.subtype (Neg R.hole)).sum (G.darts.subtype R.port)

def node : R.Ray → R.Hub
  | edge d => .inl (A.vertex d)
  | up p => .inl (A.vertex p.val)
  | down p => .inr (R.mouth p)

def reverse : R.Ray → R.Ray
  | edge d => edge (A.rev d)
  | up p => down p
  | down p => up p

noncomputable def entry (d : D) : R.Ray :=
  if h : R.port d then up ⟨d,h⟩ else edge d

noncomputable def turn : R.Ray → R.Ray
  | edge d => R.entry (A.rot d)
  | up p => edge p.val
  | down p => down (R.earlier p)

noncomputable def fan : Layout R.Hub R.Ray := ⟨R.node,R.reverse,R.turn⟩

noncomputable def base (d : D) : R.Tile :=
  if h : R.port d then .inr ⟨d,h⟩ else .inl ⟨face d,h⟩

noncomputable def tile : R.Ray → R.Tile
  | edge d => R.base d
  | up p => .inr (R.earlier p)
  | down p => .inr p

theorem edge_tile (p : R.Port) : R.base p.val = .inr p := by
  simp [base,p.property]

theorem base_adj (d) (h : ¬R.port d) : R.base (A.next d) = R.base d := by
  have q := R.forward d
  simp only [base,dite_eq_right h,dite_eq_right (show ¬R.port (A.next d) from mt q.mp h)]
  exact congrArg Sum.inl (Subtype.ext (R.ok.regions.fixed _))

theorem face_tile (d) : ∃ u, R.base u = d := by
  rcases d with ⟨f,h⟩|p
  · obtain ⟨u,rfl⟩ := R.ok.regions.full f
    exact ⟨u,by rw [base,dite_eq_right (show ¬ R.port u from h)]⟩
  · exact ⟨p.val,R.edge_tile p⟩

theorem edge_next (d) : R.fan.next (edge d) = R.entry (A.next d) := rfl

theorem next_free (d) (h : ¬ R.port d) : R.fan.next (edge d) = edge (A.next d) := by
  rw [R.edge_next,entry,dite_eq_right (mt (R.forward _).mp h)]

theorem next_port (p : R.Port) : R.fan.next (edge p.val) = up (R.later p) := by
  rw [R.edge_next,entry,dite_eq_left ((R.forward _).mpr p.property)]
  rfl

end Region
end Planar.QCircuit.Layout
