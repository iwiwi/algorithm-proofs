module

public import Diameter.OpenIndex

@[expose] public section

/-!
# Every opened component reaches a retained corner
-/

namespace Diameter.Opening

open Planar.QCircuit Islands

variable {X Y F C : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m : Nat} {a : Atlas u} {v : Node u → C} {g : Cell u F → C}

namespace Atlas

theorem other (a : Atlas u) (y : Y) (no : ¬u.kept y) :
    a.model.End (.inl y) = a.slot (G.rev y) := by
  simp [Layout.End,model,vertex,reverse,a.clear no]

theorem finish (a : Atlas u) (y : Y) :
    project u (a.model.End (.inl y)) = G.End y := by
  by_cases b : u.kept y
  · obtain ⟨d,rfl⟩ := b
    have e : a.model.End (.inl (u.dart d)) = .inr (u.p.A.next d) := by
      simp [Layout.End,model,reverse,a.direct,vertex]
    rw [e,project,←u.sits.head,Layout.next_vertex u.p.G.toValid,Layout.End,u.sits.head,
      u.sits.rev]
    rfl
  rw [a.other y b,a.maps]; rfl

end Atlas

def tag (g : Cell u F → C) (p : u.p.F) := g (.inr p)

theorem on_corner (t : Labels a.model (Atlas.region u face) v g) (d : u.p.D) :
    v (.inr d) = tag g (u.p.face d) := by
  have p : v (.inr (u.p.A.next (u.p.region.pre d))) =
      g (.inr (u.p.face (u.p.region.pre d))) := t.place (.inr (u.p.region.pre d))
  rwa [u.p.region.inv.right,u.p.region.pre_same] at p

theorem touches (S : G.Valid face) (t : Labels a.model (Atlas.region u face) v g) :
    Covers v (tag g) := by
  let P (x : X) := ∀ z, project u z = x → ∃ d, v z = tag g d
  have known (x : X) (p : u.inside x) : P x := by
    rintro (z|d) eq
    · exact (z.property (Eq.mpr (congrArg u.inside eq) p)).elim
    exact ⟨_,on_corner t d⟩
  have step (y : Y) (p : P (G.vertex y)) : P (G.End y) := by
    by_cases e : u.inside (G.End y)
    · exact known _ e
    intro z hz
    obtain ⟨i,h⟩ := p (a.slot y) (a.maps y)
    have l : z = a.model.End (.inl y) :=
      node_unique (fun h => e (hz ▸ h)) (hz.trans (a.finish y).symm)
    exact ⟨i,(congrArg v l).trans ((t.edge (.inl y)).symm.trans h)⟩
  constructor
  · intro z
    exact S.link P step _ _ (known _ (u.belongs u.s.start)) z rfl
  intro b
  obtain ⟨d,rfl⟩ := u.p.G.regions.full b
  exact ⟨_,on_corner t d⟩

theorem unique (S : G.Sphere face n h f) (o : Enumeration (Outside u))
    (t : Labels a.model (Atlas.region u face) v g) (M : Index C m)
    {p q : u.p.F} (eq : tag g p = tag g q) : p = q :=
  tally_single (t.saturation (touches S.toValid t) M
    (pointIndex u S.vertices o) (darts u S.darts) (faces u S.faces)
    u.p.G.faces (euler u S) p).1 eq

def disk (S : G.Sphere face n h f) (o : Enumeration (Outside u))
    (t : Labels a.model (Atlas.region u face) v g) (M : Index C m) (p : u.p.F)
    (s : SectionAt a.model v g (tag g p)) :
    (t.home (tag g p)).Sphere (t.label (tag g p)) s.vertices.n s.darts.n s.faces.n :=
  s.sphere t (pointIndex u S.vertices o) (darts u S.darts) (faces u S.faces)
    (t.saturation (touches S.toValid t) M (pointIndex u S.vertices o)
      (darts u S.darts) (faces u S.faces) u.p.G.faces (euler u S) p).2

end Diameter.Opening
