module

public import Diameter.Circular

@[expose] public section

namespace Diameter.PathOrder

open Planar.QCircuit Planar.Target Planar.QFace
open scoped Classical

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  {t : A.Tree} {x : V} {a b c d e u v z s g : D}

/-- The dart u leaves x along the path to the occurrence a, in a
tree rooted at the destination. -/
structure Branch (t : A.Tree) (x : V) (u a : D) : Prop where
  atX : A.vertex u = x
  up : t.Up (A.rev u)
  below : t.Under (A.End u) (A.vertex a)

theorem Branch.bounds (S : A.Sphere face n h f) (start : A.vertex s = t.root)
    (p : Branch t x u a) :
    rank t s u < rank t s a ∧ rank t s a ≤ rank t s (A.rev u) := by
  have h := inside_bounds S start p.up.1 p.below
  rw [p.up.2,t.dual] at h
  exact h

theorem Branch.child_ne (p : Branch t x u a) : ¬ t.Under (A.End u) x := by
  have e : t.parent (A.End u) = x := by
    unfold Layout.Tree.parent Layout.End
    rw [p.up.2,t.dual,p.atX]
  rw [←e]
  exact t.parent_ne p.up.1

/-- There is no occurrence at x during the excursion into a child. -/
theorem Branch.gap (S : A.Sphere face n h f) (_start : A.vertex s = t.root)
    (p : Branch t x u a) (atD : A.vertex d = x) (lt : rank t s u < rank t s d) :
    rank t s (A.rev u) < rank t s d := by
  have outside : ¬t.Under (A.End u) (A.vertex d) := by rw [atD]; exact p.child_ne
  by_cases eq : rank t s d = rank t s (A.rev u)
  · have id := rank_inj S eq
    exact (outside (by rw [id]; exact .self)).elim
  apply Nat.lt_of_not_ge
  intro le
  have e := (enter_before S p.up.1 (show rank t s d < rank t s (A.rev u) by omega)
    outside .self).1
  rw [p.up.2,t.dual] at e
  omega

theorem Branch.before (S : A.Sphere face n h f) (start : A.vertex s = t.root)
    (p : Branch t x u a) (q : Branch t x v b) (ne : u ≠ v) :
    rank t s u < rank t s v ↔ rank t s a < rank t s b := by
  have first := p.bounds S start
  have second := q.bounds S start
  constructor
  · intro lt
    have := p.gap S start q.atX lt
    omega
  intro lt
  have diff : rank t s u ≠ rank t s v := fun h => ne (rank_inj S h)
  by_cases go : rank t s v < rank t s u
  · have := q.gap S start p.atX go
    omega
  omega

theorem Branch.single (S : A.Sphere face n h f) (start : A.vertex s = t.root)
    (p : Branch t x u a) (q : Branch t x u b) (mid : Branch t x z c)
    (l : rank t s a < rank t s c) (r : rank t s c < rank t s b) :
    z = u := by
  apply Classical.byContradiction
  intro ne
  have := (p.before S start mid (Ne.symm ne)).mpr l
  have := (mid.before S start q ne).mpr r
  omega

theorem rank_cyc (S : A.Sphere face n h f) (t : A.Tree) (s g a b c : D) :
    cyc (rank t s a) (rank t s b) (rank t s c) ↔
    cyc (rank t g a) (rank t g b) (rank t g c) := by
  by_cases eq : a = b
  · subst b; unfold cyc; omega
  have o : Orbits (contour t) (fun _ => ()) :=
    ⟨by rintro ⟨⟩; exact ⟨s,rfl⟩,fun a b => ⟨fun _ => full S _ _ _,fun _ => rfl⟩⟩
  unfold rank
  exact (offset_cyc o rfl rfl rfl eq).trans (offset_cyc o rfl rfl rfl eq).symm

theorem Branch.circular (S : A.Sphere face n h f) (start : A.vertex s = t.root)
    (p : Branch t x u a) (q : Branch t x v b) (mid : Branch t x z c)
    (ne : u ≠ v) (hit : cyc (rank t s a) (rank t s c) (rank t s b)) :
    z = u ∨ z = v ∨ cyc (rank t s u) (rank t s z) (rank t s v) := by
  by_cases left : z = u
  · exact .inl left
  by_cases right : z = v
  · exact .inr (.inl right)
  exact .inr (.inr ((cyc_iff (p.before S start mid (Ne.symm left))
    (mid.before S start q right) (q.before S start p (Ne.symm ne))).mpr hit))

end Diameter.PathOrder
