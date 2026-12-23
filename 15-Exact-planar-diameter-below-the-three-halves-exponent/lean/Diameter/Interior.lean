module

public import Diameter.Reserve

@[expose] public section

/-!
# No shared interior vertices

At an unmarked vertex every angle of the parent must still be
present. In particular no incident dart can be owned on the other
side. This also handles edges that bound two holes of the parent.
-/

namespace Diameter.Carve

open Planar.QCircuit Planar.QPiece Planar.Target Decor

variable {X Y : Type} {G : Layout X Y} {u v w : Patch G}
  {b i j : Bool} {c : Choice u.p b} {x : X} {k r L : Nat}

def Inherit (u v : Patch G) := ∀ x, v.inside x → u.marked x → v.marked x
def Meet (v w : Patch G) := ∀ x, v.inside x → w.inside x → v.marked x ∧ w.marked x

structure Separated (u v w : Patch G) : Prop where
  left : Inherit u v
  right : Inherit u w
  both : Meet v w

namespace Grid

variable (a : Grid u c i) {cap : u.p.h ≤ 2^k}

theorem incident (free : ¬(a.patch cap).out.marked x)
    (d : (sector u c i).Dart) (hit : G.vertex (u.dart d.val) = x) :
    ¬u.p.region.port d.val ∧ u.p.region.owns (c.split.color i) d.val ∧
    u.p.region.owns (c.split.color i) (u.p.A.rev d.val) ∧
    ¬u.p.region.port (u.p.A.rev d.val) := by
  let z := (a.patch cap).out
  have absent : ¬z.p.region.port d := fun h => free ⟨d,h,hit⟩
  have miss := mt (a.ports (cap:=cap) d).mpr absent
  have rev : ¬z.p.region.port (z.p.A.rev d) := by
    intro h
    refine free ⟨z.p.A.next (z.p.A.rev d),(z.p.region.forward _).mpr h,?_⟩
    rw [←z.sits.head,Layout.next_vertex z.p.G.toValid,Layout.End,z.p.G.dual d,z.sits.head d]
    exact hit
  have hh : ¬z.p.region.port ((sector u c i).rev d) := by
    have eq : z.p.A.rev = (sector u c i).rev :=
      congrArg Layout.rev a.same
    rw [←eq]
    exact rev
  have other := mt (a.ports (cap:=cap) ((sector u c i).rev d)).mpr hh
  exact ⟨fun q => miss (.inl q),Classical.byContradiction (fun q => miss (.inr q)),
    Classical.byContradiction (fun q => other (.inr q)),fun q => other (.inl q)⟩

theorem full (free : ¬(a.patch cap).out.marked x) (inside : (a.patch cap).out.inside x)
    (d : u.p.D) (hit : G.vertex (u.dart d) = x) :
    ¬u.p.region.port d ∧ u.p.region.owns (c.split.color i) d ∧
    u.p.region.owns (c.split.color i) (u.p.A.rev d) := by
  obtain ⟨v,rfl⟩ := inside
  have here : u.p.A.vertex d = v.val := u.sits.vertices _ _ ((u.sits.head _).trans hit)
  obtain ⟨e,m,p⟩ := v.property
  have step (g : u.p.D) (b : (sector u c i).keep g ∧ u.p.A.vertex g = v.val) :
      (sector u c i).keep (u.p.A.rot g) ∧ u.p.A.vertex (u.p.A.rot g) = v.val := by
    have rh : G.vertex (u.dart g) = u.point v.val := by rw [←u.sits.head,b.2]
    have both := a.incident free ⟨g,b.1⟩ rh
    have no : ¬u.p.region.port (u.p.A.rev g) := both.2.2.2
    refine ⟨Or.inl ?_,(u.p.G.stars.fixed _).trans b.2⟩
    have rot : u.p.A.next (u.p.A.rev g) = u.p.A.rot g := by
      rw [Layout.next,u.p.G.dual]
    rw [←rot,Layout.Region.owns,u.p.region.base_adj _ no]
    exact both.2.2.1
  have k := Along.transport (fun q => (sector u c i).keep q ∧ u.p.A.vertex q = v.val)
    step ((u.p.G.stars.iff e d).mp (p.trans here.symm)) ⟨m,p⟩
  have z := a.incident free ⟨d,k.1⟩ hit
  exact ⟨z.1,z.2.1,z.2.2.1⟩

theorem inherit_marks : Inherit u (a.patch cap).out := by
  rintro x h ⟨d,p,e⟩
  exact Classical.byContradiction (fun free => (a.full free h d e).1 p)

theorem common (t : Grid u c j) (diff : i ≠ j) (m : (a.patch cap).out.inside x)
    (n : (t.patch cap).out.inside x) : (a.patch cap).out.marked x := by
  obtain ⟨v,rfl⟩ := n
  obtain ⟨d,hd,eq⟩ := v.property
  have head : G.vertex (u.dart d) = u.point v.val := by rw [←u.sits.head,eq]
  apply Classical.byContradiction
  intro free
  obtain ⟨_,l,r⟩ := a.full free m d head
  cases i <;> cases j
  · contradiction
  · rcases hd with g|g
    · exact g l
    exact g r
  · rcases hd with g|g
    · exact l g
    exact r g
  contradiction

theorem separated (l : Grid u c false) (r : Grid u c true) :
    Separated u (l.patch cap).out (r.patch cap).out :=
  ⟨l.inherit_marks,r.inherit_marks,fun _ m n => ⟨l.common r (by decide) m n,
    r.common l (by decide) n m⟩⟩

end Grid
end Diameter.Carve
