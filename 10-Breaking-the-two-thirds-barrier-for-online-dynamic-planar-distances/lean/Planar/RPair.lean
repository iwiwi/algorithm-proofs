module
public import Planar.RReflect
public import Planar.QAssemble

@[expose] public section

namespace Planar.RTrace
open Planar.QCircuit Planar.QCircuit.Layout Planar.QPiece
open scoped Classical

variable {p : Piece} {pad cap fee : Nat} {w : p.D → Nat} {c : p.A.Code pad cap}
    {a b v x y : p.V} {S : p.V → Prop} {C : Division p} {T : C.Arc S → Nat}

noncomputable def embed (C : Division p) (c : p.A.Code pad cap) (bd : Bounded p fee w) (i : C.I) :
    Embed p (C.child i) (c.weight w) (snap c w).dist (C.price c fee w i)
      (snap ((C.atChild i).code c) (C.localPrice fee w i)).dist :=
  ⟨C.atChild i,(snap c w).model,(snap _ _).model,C.lower c bd i⟩

structure Arm (C : Division p) (S : p.V → Prop) (δ : p.V → p.V → Nat)
    (T : C.Arc S → Nat) (a y : p.V) (e : C.Arc S) : Prop where
  tip : (C.union S).head e = y
  strict : (C.union S).tail e ≠ y
  tight : δ a y = δ a ((C.union S).tail e) + T e

theorem Arm.via {e : C.Arc S} (h : Arm C S (snap c w).dist T a y e)
    (ok : C.Encoded c S fee w T) (bd : Bounded p fee w) :
    Via (snap c w).dist y a ((C.union S).tail e) ∧ (embed C c bd e.i).tight e.x e.y := by
  have eq : T e = (snap ((C.atChild e.i).code c) (C.localPrice fee w e.i)).dist e.x e.y :=
    Option.some.inj (exact_unique (ok e) (Piece.correct _ _ _ _))
  have u : (snap c w).dist ((C.union S).tail e) ((C.union S).head e) ≤ T e :=
    eq.symm ▸ (embed C c bd e.i).le e.x e.y
  rw [h.tip] at u
  have g := (snap c w).model.E.triangle a ((C.union S).tail e) y
  have t := h.tight
  refine ⟨by unfold Via; omega,?_⟩
  change (snap c w).dist ((C.union S).tail e) ((C.union S).head e) =
    (snap ((C.atChild e.i).code c) (C.localPrice fee w e.i)).dist e.x e.y
  rw [h.tip]; omega

theorem Arm.source {e : C.Arc S} : C.visible S ((C.union S).tail e) :=
  (C.all_visible _ _ _).mpr e.a

theorem on_arm {e : C.Arc S} (ok : C.Encoded c S fee w T) (bd : Bounded p fee w)
    (g : First (snap c w).dist (C.visible S) a b v y)
    (m : Meeting (snap c w).dist a b v x) (a₁ : Arm C S (snap c w).dist T a y e) :
    Via (snap c w).dist y ((C.union S).tail e) x :=
  g.arm (snap c w).model m Arm.source (a₁.via ok bd).1 a₁.strict

theorem across {e d : C.Arc S} (ok : C.Encoded c S fee w T) (bd : Bounded p fee w)
    (g : First (snap c w).dist (C.visible S) a b v y)
    (m : Meeting (snap c w).dist a b v x) (a₁ : Arm C S (snap c w).dist T a y e)
    (b₁ : Arm C S (snap c w).dist T b y d) (ne : e.i ≠ d.i) : x = y := by
  have h := on_arm ok bd g m a₁
  have q := on_arm ok bd g.swap m.swap b₁
  rw [←a₁.tip] at h
  rw [←b₁.tip] at q
  obtain ⟨z,p,_⟩ := (embed C c bd e.i).pull (a₁.via ok bd).2 h
  obtain ⟨t,r,_⟩ := (embed C c bd d.i).pull (b₁.via ok bd).2 q
  exact g.taken (snap c w).model m (.inr ⟨_,z,p,C.meet ne z t (p.trans r.symm)⟩)

theorem together {e d : C.Arc S} (ok : C.Encoded c S fee w T) (bd : Bounded p fee w)
    (g : First (snap c w).dist (C.visible S) a b v y)
    (m : Meeting (snap c w).dist a b v x) (a₁ : Arm C S (snap c w).dist T a y e)
    (b₁ : Arm C S (snap c w).dist T b y d) (eq : e.i = d.i)
    {z : C.V e.i} (child : Meeting (snap ((C.atChild e.i).code c) (C.localPrice fee w e.i)).dist
      e.x (eq.symm ▸ d.x) e.y z) : (C.atChild e.i).v z = x := by
  obtain ⟨i,r,s,l,h⟩ := e
  obtain ⟨j,t,u,o,q⟩ := d
  change i = j at eq
  subst j
  have same : s = u := (C.atChild i).unique _ _ (a₁.tip.trans b₁.tip.symm)
  subst u
  let R := embed C c bd i
  let M := (snap c w).model
  obtain ⟨l₁,t₁⟩ := a₁.via ok bd
  obtain ⟨l₂,t₂⟩ := b₁.via ok bd
  have ay : R.J.v s = y := a₁.tip
  subst y
  have p := R.meet t₁ t₂ child ⟨on_arm ok bd g m a₁,on_arm ok bd g.swap m.swap b₁⟩
  have ax := (compose M l₁ (R.up t₁ child.common.1)).1
  have bx := (compose M l₂ (R.up t₂ child.common.2)).1
  have ap := subpath M g.common.1 ax
  have bp := subpath M g.common.2 bx
  have both := m.first _ ⟨ap.1,bp.1⟩
  exact converse M (subpath M ap.2 p).1 both

end Planar.RTrace
