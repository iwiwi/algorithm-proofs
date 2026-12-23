module

public import Diameter.Rotation.QSide

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout.Region
open Planar.Target Ray
open scoped Classical

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  (R : A.Region face) {P : R.Tile → Prop}

def Interior (P : R.Tile → Prop) (x : F) :=
  ¬ R.hole x ∧ ∀ e, face e = x → R.owns P e

theorem inside (P : R.Tile → Prop) (d : D) :
    R.Interior P (face d) ↔ ¬R.port d ∧ R.owns P d := by
  refine ⟨fun p => ⟨p.1,p.2 _ rfl⟩,?_⟩
  rintro ⟨h,g⟩
  exact ⟨h,fun _ eq => by rw [owns,←R.unchanged eq.symm h]; exact g⟩

theorem outside (P : R.Tile → Prop) (d) (gone : ¬R.keep P d) :
    R.Interior P (face d) = R.Interior P (face (A.rev d)) := by
  exact propext ⟨fun h => False.elim (gone (.inl (h.2 _ rfl))),
    fun h => False.elim (gone (.inr (h.2 _ rfl)))⟩

variable (G : A.Sphere face n h f) (w : (R.fan.mirror R.tile).Bond P)

noncomputable def lost (G : A.Sphere face n h f) (w : (R.fan.mirror R.tile).Bond P) :=
  Neg ((R.side w).transferColor G.darts (R.Interior P))

theorem is_hole (d : (R.side w).Dart) :
    R.lost G w ((R.side w).label d) ↔ R.port d.val ∨ ¬R.owns P d.val := by
  have t := (R.side w).transfer_ok G.darts (R.outside P) d
  unfold lost Neg
  rw [t,R.inside]
  constructor
  · intro ne
    by_cases m : R.port d.val
    · exact .inl m
    · exact .inr fun e => ne ⟨m,e⟩
  · rintro (h|h) e
    · exact e.1 h
    · exact h e.2

theorem child_tri (d : (R.side w).Dart) (no : ¬R.lost G w ((R.side w).label d)) :
    (R.side w).small.next ((R.side w).small.next ((R.side w).small.next d)) = d := by
  let s := R.side w
  have step (e : s.Dart) (free : ¬R.lost G w (s.label e)) :
      (s.small.next e).val = A.next e.val := by
    have m : R.Interior P (face e.val) :=
      (R.inside _ _).mpr ⟨fun q => free ((R.is_hole G w e).mpr (.inl q)),
        Classical.byContradiction fun q => free ((R.is_hole G w e).mpr (.inr q))⟩
    exact s.retain e (.inl (m.2 _ (R.ok.regions.fixed _)))
  have good (e : s.Dart) (free : ¬R.lost G w (s.label e)) :
      ¬R.lost G w (s.label (s.small.next e)) := by
    rwa [(s.valid G.darts).regions.fixed]
  have free : ¬R.port d.val := fun p => no ((R.is_hole _ _ _).mpr (.inl p))
  apply Subtype.ext
  rw [step _ (good _ (good _ no)),step _ (good _ no),step _ no,R.natural _ free]

noncomputable def child (G : A.Sphere face n h f) (w : (R.fan.mirror R.tile).Bond P) :
    (R.side w).small.Region (R.side w).label :=
  let s := R.side w
  let I := G.darts.subtype s.keep
  ⟨s.valid G.darts,fun d e => R.loopless d.val (congrArg Subtype.val e),R.lost G w,
    R.child_tri G w,I.pre s.small.next,I.pre_ok (s.valid G.darts).regions,
    R.stamp.map (fun e d => e d.val)⟩

theorem child_port (d : (R.side w).Dart) :
    (R.child G w).port d ↔ R.port d.val ∨ ¬R.owns P d.val := R.is_hole G w d

theorem opposite (P : R.Tile → Prop) (d) :
    R.owns (Neg P) d ↔ ¬R.owns P d := Iff.rfl

theorem double (P : R.Tile → Prop) : Neg (Neg P) = P := by funext u; simp [Neg]

theorem other (w : (R.fan.mirror R.tile).Bond P) : (R.fan.mirror R.tile).Bond (Neg P) := by
  obtain ⟨d,h⟩ := w.hit
  exact ⟨w.no,by rw [R.double]; exact w.yes,⟨d,(neg_cut _ _ _).mpr h⟩⟩

theorem child_in (x : (R.side w).Vertex) (p : (R.child G w).mark x) :
    R.mark x.val ∨ A.Active (R.keep (Neg P)) x.val := by
  obtain ⟨d,e,hit⟩ := p
  have same : A.vertex d.val = x.val := congrArg Subtype.val e
  rcases (R.child_port _ _ _).mp hit with h|h
  · exact .inl ⟨_,same,h⟩
  · exact .inr ⟨_,.inl h,same⟩

end Planar.QCircuit.Layout.Region
