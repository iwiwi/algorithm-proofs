module

public import Diameter.Panel
public import Diameter.MapList

@[expose] public section

/-!
# Listing retained vertices and arcs

The patch has its own compact identifiers. This works even when the
patch is tiny compared with the input graph.
-/

namespace Diameter.Opening

open Planar.QCircuit Seeded

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k : Nat} {p : u.p.F} {o : Origin G} {r : Gallery u face n}

abbrev Live (o : Origin G) (u : Patch G) :=
  {v : u.p.V // o.point (u.point v)}

namespace Live

def place (x : Live o u) : o.Point := ⟨u.point x.val,x.property⟩

theorem one (x y : Live o u) (e : place x = place y) : x = y :=
  Subtype.ext (u.sits.vertices _ _ (congrArg Subtype.val e))

theorem inside (x : Live o u) : u.inside (place x).val := ⟨x.val,rfl⟩

theorem full (x : o.Point) (a : u.inside x.val) : ∃ y : Live o u, place y = x := by
  obtain ⟨v,q⟩ := a
  exact ⟨⟨v,by rw [q]; exact x.property⟩,Subtype.ext q⟩

def vertices (o : Origin G) (u : Patch G) (cap : u.p.n ≤ 2^k) :
    Meter (Enumeration (Live o u)) :=
  Enumeration.filtered u.p.G.vertices (fun x => o.point (u.point x))
    (fun _ => Iff.rfl) cap

theorem bound (I : Enumeration (Live o u)) : I.n ≤ u.p.n :=
  Nat.le_trans (Nat.le_of_eq (I.ix.equal (u.p.G.vertices.subtype _))) (Index.bound ..)

def port (i : Port o u p) : Live o u :=
  ⟨u.p.A.vertex i.val,by rw [u.sits.head];exact i.property.2⟩

theorem here (i : Port o u p) : place (port i) = endpoint i :=
  Subtype.ext (u.sits.head _)

def hit (d : u.p.D) (q : o.arc (u.dart d)) : Live o u :=
  ⟨u.p.A.vertex d,by rw [u.sits.head];exact o.head _ q⟩

def arc (o : Origin G) (u : Patch G) (d : u.p.D) : Option (Seeded.Edge (Live o u)) :=
  if z : o.arc (u.dart d) then
    some ⟨hit (u.p.A.rev d) (by rw [u.sits.rev,o.flip]; exact z),hit d z,o.w (u.dart d)⟩
  else none

def original (o : Origin G) (u : Patch G) := u.p.G.darts.list.filterMap (arc o u)

theorem count (o : Origin G) (u : Patch G) : (original o u).length ≤ u.p.h := by
  have h := List.length_filterMap_le (arc o u) u.p.G.darts.list
  rwa [u.p.G.darts.length] at h

variable {x y : Live o u} {c : Int}

theorem mem :
    net (original o u) x y c ↔ o.retained u (place x) (place y) c := by
  unfold net original
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨d,_,h⟩
    unfold arc at h
    split at h
    next t =>
      obtain ⟨e,l,r⟩ := Seeded.Edge.mk.inj (Option.some.inj h)
      subst x y c
      exact ⟨_,t,⟨d,rfl⟩,by
        change G.vertex (G.rev (u.dart d)) = u.point (u.p.A.vertex (u.p.A.rev d))
        rw [u.sits.head,u.sits.rev],(u.sits.head _).symm,rfl⟩
    contradiction
  rintro ⟨_,q,⟨d,rfl⟩,src,dst,rfl⟩
  refine ⟨d,u.p.G.darts.all _,?_⟩
  rw [arc,dite_eq_left q]
  congr 2
  · apply Subtype.ext
    apply u.sits.vertices
    change u.point (u.p.A.vertex (u.p.A.rev d)) = _
    rw [u.sits.head,u.sits.rev]
    exact src
  apply Subtype.ext
  apply u.sits.vertices
  change u.point (u.p.A.vertex d) = _
  rw [u.sits.head]
  exact dst

def portion (o : Origin G) (r : Gallery u face n) (p : u.p.F)
    (x y : Live o u) (c : Int) :=
  ∃ i j : Port o u p, endpoint i = place x ∧ endpoint j = place y ∧
    Shortest (r.graph o p) (node r.parts.ok i) (node r.parts.ok j) c

def link (l : Panel r o p k) (ij : Port o u p × Port o u p) :
    Meter (Seeded.Edge (Live o u)) :=
  let d := l.query ij.1 (node r.parts.ok ij.2)
  ⟨⟨port ij.1,port ij.2,d.out⟩,d.work+4⟩

def clique (l : Panel r o p k) :=
  (Meter.batch (l.sites.ix.times l.sites.ix).list (link l)).add (2+l.sites.b*l.sites.b)

theorem size (l : Panel r o p k) : (clique l).out.length = l.sites.b*l.sites.b := by
  rw [clique,Meter.add_out,Meter.batch_length,Index.length]

theorem bill (l : Panel r o p k) :
    (clique l).work ≤ 2+l.sites.b*l.sites.b +
      (1+(2+(Cofacial.price k+4))*(l.sites.b*l.sites.b)) := by
  have c := Meter.batch_cost (xs:=(l.sites.ix.times l.sites.ix).list) (f:=link l)
    (p:=Cofacial.price k+4) (fun ij _ => Nat.add_le_add_right (l.price _ _) _)
  rw [Index.length] at c
  exact Nat.add_le_add_left c _

theorem mem_clique (l : Panel r o p k) :
    net (clique l).out x y c ↔ portion o r p x y c := by
  rw [net,clique,Meter.add_out,Meter.batch_mem]
  constructor
  · rintro ⟨⟨i,j⟩,_,q⟩
    obtain ⟨e,f,g⟩ := Seeded.Edge.mk.inj q
    subst x y c
    exact ⟨i,j,(here i).symm,(here j).symm,l.shortest i _⟩
  rintro ⟨i,j,e,f,g⟩
  have u := l.shortest i (node r.parts.ok j)
  have h : (l.query i (node r.parts.ok j)).out = c :=
    Int.le_antisymm (u.2 _ g.1) (g.2 _ u.1)
  refine ⟨(i,j),Index.all ..,?_⟩
  change Seeded.Edge.mk (port i) (port j) (l.query i (node r.parts.ok j)).out = _
  rw [one _ _ ((here i).trans e),one _ _ ((here j).trans f),h]

end Live
end Diameter.Opening
