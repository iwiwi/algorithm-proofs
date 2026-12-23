module

public import Diameter.Touches

@[expose] public section

namespace Diameter.Opening

open Planar.QCircuit Islands

variable {X Y F C : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m : Nat} {a : Atlas u} {v : Node u → C} {g : Cell u F → C} {p : u.p.F}

theorem prior_gap {y w : Y} (s : Skip G.rot u.kept y w) (different : y ≠ w) :
    ∃ z, ¬u.kept z ∧ G.rot z = w := by
  induction s with
  | hit => contradiction
  | @pass x y no _ ih =>
    by_cases q : G.rot x = y
    · exact ⟨x,no,q⟩
    exact ih q

theorem full_corner (S : G.Sphere face n h f) (d : u.p.D) (free : ¬u.p.region.port d)
    (y : Y) (e : a.slot y = .inr d) : y = u.dart d := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨z,no,r⟩ := prior_gap ((a.loc y d).mp e) ne
  let q := u.p.region.pre d
  have h : u.s.port q = false :=
    Bool.eq_false_iff.mpr (mt (u.s.marked _).mp (mt (u.p.region.back d).mp free))
  have eq := u.sits.whole _ h
  rw [show u.p.A.next q = d from u.p.region.inv.right d,Layout.next,←u.sits.rev] at eq
  have same := S.darts.onto_inj S.stars.onto _ _ (r.trans eq)
  exact no ⟨_,same.symm⟩

def rim (u : Patch G) (p : u.p.F) (z : Node u) := ∃ d, u.p.face d = p ∧ z = .inr d

theorem empty_step (S : G.Sphere face n h f) (free : ¬u.p.region.hole p)
    (e : Edge u) (b : rim u p (a.model.vertex e)) : rim u p (a.model.End e) := by
  obtain ⟨d,rfl,eq⟩ := b
  cases e with
  | inl y =>
    obtain rfl := full_corner S d free y (a:=a) eq
    refine ⟨_,u.p.G.regions.fixed d,?_⟩
    simp [Layout.End,Atlas.model,Atlas.reverse,Atlas.vertex,a.direct]
  | inr q =>
    have r : u.p.A.next q = d := Sum.inr.inj eq
    subst d
    exact ⟨q,(u.p.G.regions.fixed q).symm,a.here q⟩

theorem ordinary (S : G.Sphere face n h f) (t : Labels a.model (Atlas.region u face) v g)
    (free : ¬u.p.region.hole p) {z : Node u} (e : v z = tag g p) : rim u p z := by
  obtain ⟨d,rfl⟩ := u.p.G.regions.full p
  exact t.linked _ (empty_step S free) (.inr d) z ((on_corner t d).trans e.symm)
    ⟨d,rfl,rfl⟩

theorem outside_hole (S : G.Sphere face n h f)
    (t : Labels a.model (Atlas.region u face) v g) (x : Outside u)
    (e : v (.inl x) = tag g p) : u.p.region.hole p := by
  apply Classical.byContradiction
  intro free
  obtain ⟨_,_,eq⟩ := ordinary S t free e
  contradiction

theorem missing_hole (S : G.Sphere face n h f)
    (t : Labels a.model (Atlas.region u face) v g) {y : Y} (no : ¬u.kept y)
    (e : v (a.slot y) = tag g p) : u.p.region.hole p := by
  apply Classical.byContradiction
  intro free
  obtain ⟨d,hd,eq⟩ := ordinary S t free e
  subst p
  exact no ⟨_,(full_corner S d free _ eq).symm⟩

theorem triangular (tri : G.Tri) (S : G.Sphere face n h f) (o : Enumeration (Outside u))
    (t : Labels a.model (Atlas.region u face) v g) (M : Index C m) (p : u.p.F)
    (e : Islands.Dart a.model v (tag g p))
    (internal : (t.label (tag g p) e).val ≠ .inr p) :
    let next := (t.home (tag g p)).next
    next (next (next e)) = e := by
  apply Subtype.ext
  change a.model.next (a.model.next (a.model.next e.val)) = e.val
  rcases e with ⟨y|d,h⟩
  · dsimp only
    rw [a.next S.toValid,a.next S.toValid,a.next S.toValid,tri]
  have eq : tag g p = tag g (u.p.face d) := h.trans (t.place (.inr d))
  have same := unique S o t M eq
  exact (internal (congrArg Sum.inr same.symm)).elim

end Diameter.Opening
