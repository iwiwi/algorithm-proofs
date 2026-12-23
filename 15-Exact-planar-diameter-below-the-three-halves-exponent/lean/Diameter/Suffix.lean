module

public import Diameter.Canonical

@[expose] public section

/-!
# Consistency of the minimum tight incoming dart rule

If a chosen path visits x then the final part is the chosen path
from x. A tied incoming dart at a suffix destination is also tight
when the whole prefix is used.
-/

namespace Diameter.Multiple.Paths

open Planar.QCircuit

variable {V D : Type} {A : Layout V D}
  {w : D → Int} {order : D → Nat} (P : Paths A w order)
  {s x y z : V}

abbrev On (s x z : V) := (P.tree s).Under x z

theorem nonroot : x ≠ (P.tree s).root ↔ x ≠ s := by rw [P.root]

theorem start (s z : V) : P.On s s z := by
  have h := (P.tree s).start z
  rwa [P.root] at h

theorem edge (s x : V) (ne : x ≠ s) :
    Tight A w P.dist s x ((P.tree s).pick x) :=
  ⟨(P.tree s).origin x,P.cost _ _ ne⟩

theorem triangle (s x z : V) : P.dist s z ≤ P.dist s x + P.dist x z :=
  P.real.walk (P.real x z).1 s

theorem last (s : V) (e : D) : P.dist s (A.vertex e) ≤ P.dist s (A.End e) + w e :=
  P.real.walk (.one ⟨e,rfl,rfl,rfl⟩) s

theorem along (q : P.On s x z) : P.dist s z = P.dist s x + P.dist x z := by
  induction q with
  | self => rw [P.real.self,Int.add_zero]
  | child y ne _ ih =>
    have a := P.triangle s x y
    have b := P.cost s y (P.nonroot.mp ne)
    have c := P.last x ((P.tree s).pick y)
    rw [(P.tree s).origin] at c
    unfold Layout.Tree.parent at *
    omega

theorem inherited (q : P.On s x z) (ne : x ≠ z) :
    (P.tree s).pick z = (P.tree x).pick z := by
  obtain ⟨live,up⟩ := q.above ne
  have atZ := P.along q
  have atY := P.along up
  have e := P.edge s z (P.nonroot.mp live)
  have a := P.edge x z (Ne.symm ne)
  apply P.unique
  apply Nat.le_antisymm
  · apply P.best _ _ _ (P.nonroot.mp live)
    have b := P.last s ((P.tree x).pick z)
    rw [a.1] at b
    have := P.triangle s x (A.End ((P.tree x).pick z))
    have := a.2
    exact ⟨a.1,by omega⟩
  have := e.2
  unfold Layout.Tree.parent at atY
  exact P.best _ _ _ (Ne.symm ne) ⟨e.1,by omega⟩

theorem depth (q : P.On s x z) :
    (P.tree s).depth x + (P.tree x).depth z = (P.tree s).depth z := by
  induction q with
  | self =>
    have e := (P.tree x).zero
    rw [P.root] at e
    omega
  | child y ne h ih =>
    have diff : x ≠ y := fun eq => (P.tree s).parent_ne ne (eq ▸ h)
    have a := P.inherited (.child y ne h : P.On s x y) diff
    rw [(P.tree s).rise y ne,a,(P.tree x).rise y (P.nonroot.mpr (Ne.symm diff))]
    unfold Layout.Tree.parent at ih
    rw [a] at ih
    omega

theorem suffix (a : P.On s x y) (b : P.On s y z) : P.On x y z := by
  induction b with
  | self => exact .self
  | child u ne h ih =>
    have pre := a.trans h
    have diff : x ≠ u := fun eq => (P.tree s).parent_ne ne (eq ▸ pre)
    have e := P.inherited (.child u ne pre : P.On s x u) diff
    unfold Layout.Tree.parent at ih
    rw [e] at ih
    exact .child u (P.nonroot.mpr (Ne.symm diff)) ih

theorem next_exists (ne : s ≠ z) :
    ∃ y, y ≠ (P.tree s).root ∧ (P.tree s).parent y = s ∧ P.On s y z := by
  have step {v} (h : P.On s s v) (nv : s ≠ v) :
      ∃ y, y ≠ (P.tree s).root ∧ (P.tree s).parent y = s ∧ P.On s y v := by
    induction h with
    | self => contradiction
    | child u n _ ih =>
      by_cases e : s = (P.tree s).parent u
      · exact ⟨u,n,e.symm,.self⟩
      obtain ⟨y,r,q,z⟩ := ih e
      exact ⟨y,r,q,.child u n z⟩
  exact step (P.start _ _) ne

end Diameter.Multiple.Paths
