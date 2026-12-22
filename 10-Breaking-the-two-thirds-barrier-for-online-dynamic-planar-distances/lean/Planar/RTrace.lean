module
public import Planar.QWhole
public import Planar.RAlert

@[expose] public section

namespace Planar.RTrace
open Planar.QCircuit Planar.QCircuit.Layout Planar.QPiece

variable {V D F : Type} {n h f : Nat} {A : Layout V D} {face : D → F}
  {w : D → Nat} {δ : V → V → Nat}
  (M : A.Model face n h f w δ)
  {a b u v x y z : V} {d : D}

include M

theorem after_step (p : Via δ v a x) (eq : a = A.vertex d)
    (t : A.StepTo w δ v d) (ne : x ≠ a) : Via δ v (A.End d) x := by
  subst a
  have h := M.directed v
  have g := ((M.E.via_iff h _ _).mp p).above ne
  have e := (h.step _).mp t
  apply (M.E.via_iff h _ _).mpr
  simpa only [Tree.parent,e.2] using g.2

theorem compose (p : Via δ v a x) (q : Via δ v x y) : Via δ v a y ∧ Via δ y a x := by
  have t := M.E.triangle a y v
  have u := M.E.triangle a x y
  unfold Via at *; omega

theorem subpath (p : Via δ v a y) (q : Via δ y a x) : Via δ v a x ∧ Via δ v x y := by
  have t := M.E.triangle a x v
  have u := M.E.triangle x y v
  unfold Via at *; omega

theorem converse (p : Via δ v a x) (q : Via δ v x a) : a = x := by
  apply Classical.byContradiction
  intro ne
  have t := M.E.positive M.c ne
  unfold Via at *
  omega

theorem before (p : Via δ v a x) (q : Via δ v a y) : Via δ v y x ∨ Via δ v x y := by
  have f := M.E.via_iff (M.directed v)
  exact (((f _ _).mp p).compare ((f _ _).mp q)).imp (f _ _).mpr (f _ _).mpr

theorem equal (p : Meeting δ a b v x) (q : Meeting δ a b v y) : x = y :=
  converse M (p.first y q.common) (q.first x p.common)

structure First (δ : V → V → Nat) (shown : V → Prop) (a b v y : V) : Prop where
  seen : shown y
  common : Common δ a b v y
  best : ∀ u, shown u → Common δ a b v u → δ u v ≤ δ y v

variable {shown : V → Prop}

theorem First.taken (g : First δ shown a b v y)
    (p : Meeting δ a b v x) (h : shown x) : x = y := by
  apply Classical.byContradiction
  intro ne
  have t := g.best x h p.common
  have z := p.first y g.common
  have k := M.E.positive M.c ne
  unfold Via at z; omega

theorem First.endpoint (g : First δ shown a b v y)
    (p : Meeting δ a b v x) (h : y = a ∨ y = b) : x = y := by
  refine converse M (p.first y g.common) ?_
  rcases h with rfl|rfl
  · exact p.common.1
  · exact p.common.2

omit M in
theorem First.swap (g : First δ shown a b v y) : First δ shown b a v y :=
  ⟨g.seen,And.symm g.common,fun _ h m => g.best _ h m.symm⟩

theorem First.arm (g : First δ shown a b v y) (p : Meeting δ a b v x)
    (h : shown z) (r : Via δ y a z) (ne : z ≠ y) : Via δ y z x := by
  have t := subpath M g.common.1 r
  rcases before M p.common.1 t.1 with u|u
  · exact (compose M u (p.first y g.common)).2
  · have j : Common δ a b v z := ⟨t.1,(compose M p.common.2 u).1⟩
    have w := g.best z h j
    have k := M.E.positive M.c ne
    have q := t.2
    unfold Via at q; omega

end Planar.RTrace
