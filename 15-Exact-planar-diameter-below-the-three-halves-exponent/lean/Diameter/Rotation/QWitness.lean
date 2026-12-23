module

public import Diameter.Rotation.QExtend

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}

theorem Tree.arrow (a : A.Tree) {d : D} (hit : a.on d) :
    ∃ x, x ≠ a.root ∧ A.Edge d (a.pick x) := by
  rcases hit with p|p
  · exact ⟨_,p.1,.inl p.2.symm⟩
  · exact ⟨_,p.1,.inr (by rw [p.2,a.dual])⟩

theorem Edge.swap_end (ok : A.Valid face) {x y z : D} (eq : A.Edge x y) :
    A.Edge z x ↔ A.Edge z y :=
  ⟨fun e => e.trans ok eq,fun e => e.trans ok (eq.flip ok)⟩

namespace Restriction

variable (s : A.Restriction face)

theorem edges (x y : s.Dart) : s.small.Edge x y ↔ A.Edge x.val y.val :=
  or_congr ⟨fun h => congrArg Subtype.val h,Subtype.ext⟩
    ⟨fun h => congrArg Subtype.val h,fun p => Subtype.ext p⟩

theorem follows {t : A.Tree} {u : (A.mirror face).Tree} (ab : Pair t u)
    {x : F} (nx : x ≠ u.root) (I : Index D h)
    {a : s.small.Tree} (same : s.Agrees a t) (hit : s.keep (u.pick x)) (d : D)
    (gone : ¬s.keep d) :
    u.Under x (face d) = u.Under x (face (A.rev d)) := by
  apply Classical.byContradiction
  intro diff
  rcases (ab.boundary s.ok I nx d).mp diff with (rfl|rfl)|⟨_,z,_,q,no⟩
  · exact gone hit
  · exact gone ((s.sym _).mp hit)
  have dropped : ¬s.keep (t.pick z) := by
    rcases q with rfl|rfl
    · exact gone
    · exact fun h => gone ((s.sym _).mp h)
  exact no (s.avoids I same dropped ⟨u.pick x,hit⟩)

/-- A retained nontree edge has a parent face coloring which survives
    contraction, and changes on just that edge among the retained
    nontree edges. -/
theorem witness (G : A.Sphere face n h f) (a : s.small.Tree) (d : s.Dart)
    (out : a.outside d) :
    ∃ Q : F → Prop, (∀ e, ¬s.keep e → Q (face e) = Q (face (A.rev e))) ∧
      ∀ e : s.Dart, a.outside e → (A.Cross face Q e.val ↔ s.small.Edge e d) := by
  obtain ⟨t,same,u,ab⟩ := s.extend G a
  have on (e : s.Dart) (ne : a.outside e) : u.on e.val :=
    (ab.rest _).mp (fun h => ne ((same e).mpr h))
  obtain ⟨x,nx,q⟩ := u.arrow (on d out)
  have keep : s.keep (u.pick x) := by
    rcases q with e|e
    · exact e ▸ d.property
    · change d.val = A.rev (u.pick x) at e
      exact (s.sym _).mpr (e ▸ d.property)
  refine ⟨u.Under x,s.follows ab nx G.darts same keep,?_⟩
  intro e ho
  rw [s.edges,Edge.swap_end (A:=A) (x:=d.val) (y:=u.pick x) s.ok q]
  exact u.separate nx (on e ho)

noncomputable def transferColor (I : Index D h) (Q : F → Prop) (x : s.Face) :=
  Q (face ((s.valid I).regions.full x).choose.val)

theorem transfer_ok (I : Index D h) {Q : F → Prop}
    (q : ∀ e, ¬s.keep e → Q (face e) = Q (face (A.rev e))) (d : s.Dart) :
    s.transferColor I Q (s.label d) = Q (face d.val) :=
  s.glue I ((s.valid I).regions.full _).choose_spec Q q

theorem projected (G : A.Sphere face n h f) (a : s.small.Tree) (d : s.Dart)
    (out : a.outside d) :
    ∃ Q : s.Face → Prop,
      (∀ x y : s.Dart, s.Same (face x.val) (face y.val) → Q (s.label x) = Q (s.label y)) ∧
      ∀ e, a.outside e → (s.small.Cross s.label Q e ↔ s.small.Edge e d) := by
  obtain ⟨R,r,f⟩ := s.witness G a d out
  refine ⟨s.transferColor G.darts R,?_,?_⟩
  · intro x y same
    rw [s.transfer_ok _ r,s.transfer_ok _ r,same _ r]
  · intro e h
    rw [Cross,s.transfer_ok _ r,s.transfer_ok _ r]
    exact f e h

end Restriction
end Planar.QCircuit.Layout
