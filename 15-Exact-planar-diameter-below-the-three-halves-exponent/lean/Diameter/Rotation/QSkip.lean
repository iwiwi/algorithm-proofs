module

public import Diameter.Rotation.QSubset

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit
open Planar.Target

variable {D V : Type} {f : D → D} {S : D → Prop} {x y z : D} {a : D → V}

/-- Starting at x, advance to the first retained occurrence, inclusive. -/
inductive Skip (f : D → D) (S : D → Prop) : D → D → Prop
  | hit {x : D} (h : S x) : Skip f S x x
  | pass {x y : D} (no : ¬S x) (more : Skip f S (f x) y) : Skip f S x y

namespace Skip

theorem kept (p : Skip f S x y) : S y := by
  induction p with
  | hit h => exact h
  | pass _ _ ih => exact ih

theorem along (p : Skip f S x y) : Along f x y := by
  induction p with
  | hit => exact .refl
  | pass _ _ ih => exact (Along.single _ _).trans ih

theorem unique (p : Skip f S x y) (q : Skip f S x z) : y = z := by
  induction p with
  | hit h =>
    cases q with
    | hit => rfl
    | pass no _ => contradiction
  | pass no _ ih =>
    cases q with
    | hit => contradiction
    | pass _ t => exact ih t

theorem find (h : Along f x y) (e : S y) : ∃ t, Skip f S x t := by
  let bad d := ¬ ∃ t, Skip f S d t
  have step (d) (n : bad d) : bad (f d) := by
    rintro ⟨t,u⟩
    exact n ⟨t,.pass (fun ok => n ⟨d,.hit ok⟩) u⟩
  exact Classical.byContradiction
    (fun n => Along.transport bad step h n ⟨y,.hit e⟩)

theorem invariant {A : Type} (p : Skip f S x y) (v : D → A)
    (eq : ∀ d, ¬ S d → v d = v (f d)) : v x = v y := by
  induction p with
  | hit => rfl
  | pass no _ ih => exact (eq _ no).trans ih

end Skip

theorem Orbits.find (o : Orbits f a) (S : D → Prop) (x : {d // S d}) :
    ∃ y : {d // S d}, Skip f S (f x.val) y.val := by
  obtain ⟨d,h⟩ := Skip.find (o.backward _) x.property
  exact ⟨⟨d,h.kept⟩,h⟩

noncomputable def Orbits.jump (o : Orbits f a) (S : D → Prop) (x : {d // S d}) :=
  (o.find S x).choose

theorem Orbits.advance (o : Orbits f a) (S : D → Prop) (x : {d // S d}) :
    Skip f S (f x.val) (o.jump S x).val := (o.find S x).choose_spec

theorem Orbits.same (o : Orbits f a) (S : D → Prop) (x : {d // S d}) :
    a (o.jump S x).val = a x.val :=
  ((o.iff _ _).mpr ((Along.single _ _).trans (o.advance S x).along)).symm

theorem Orbits.close (o : Orbits f a) (S : D → Prop) (x y : {d // S d})
    (hit : a x.val = a y.val) : Along (o.jump S) x y := by
  let P d := ∃ u, Along (o.jump S) x u ∧ Skip f S d u.val
  have step : ∀ d, P d → P (f d) := by
    rintro d ⟨u,h,p⟩
    by_cases ok : S d
    · have v := (Skip.hit ok).unique p
      subst d
      exact ⟨_,.more h,o.advance S _⟩
    · have t : Skip f S (f d) u.val := by
        cases p with
        | hit => contradiction
        | pass _ more => exact more
      exact ⟨_,h,t⟩
  obtain ⟨u,h,p⟩ := Along.transport P step ((o.iff _ _).mp hit) ⟨_,.refl,.hit x.property⟩
  have eq : u = y := Subtype.ext (p.unique (.hit y.property))
  rwa [←eq]

end Planar.QCircuit
