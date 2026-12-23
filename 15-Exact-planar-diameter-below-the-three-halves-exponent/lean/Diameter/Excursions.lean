module

public import Diameter.Genuine

@[expose] public section

/-!
# Closing a patch using precisely its genuine hole corners
-/

namespace Diameter.Opening

open Planar.QCircuit Islands Multiple

variable {X Y F C : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m : Nat} {a : Atlas u} {v : Node u → C} {g : Cell u F → C}
  {o : Origin G} {x y : o.Point} {c : Int} {p : u.p.F}

abbrev Port (o : Origin G) (u : Patch G) (p : u.p.F) :=
  {d : u.p.D // u.p.face d = p ∧ o.point (G.vertex (u.dart d))}

def endpoint (i : Port o u p) : o.Point := ⟨G.vertex (u.dart i.val),i.property.2⟩

def node (t : Labels a.model (Atlas.region u face) v g) (i : Port o u p) :
    Fiber v (tag g p) :=
  ⟨.inr i.val,by rw [on_corner t,i.property.1]⟩

def localGraph (o : Origin G) (t : Labels a.model (Atlas.region u face) v g)
    (p : u.p.F) : Graph (Fiber v (tag g p)) :=
  network (t.home (tag g p)) (Part.cost o.w)

def close (o : Origin G) (t : Labels a.model (Atlas.region u face) v g) : Graph o.Point :=
  fun x y c => o.retained u x y c ∨ ∃ (p : u.p.F) (i j : Port o u p), u.p.region.hole p ∧
    endpoint i = x ∧ endpoint j = y ∧
    Shortest (localGraph o t p) (node t i) (node t j) c

variable (S : G.Sphere face n h f) (t : Labels a.model (Atlas.region u face) v g)
  (faithful : o.Exact) (ext : Enumeration (Outside u)) (M : Index C m)

def entry (t : Labels a.model (Atlas.region u face) v g) (openFace : u.p.region.hole p)
    (i : Port o u p) : Copy o v g :=
  ⟨.inr i.val,i.property.2,⟨p,openFace,(node t i).property.symm⟩⟩

include S t faithful ext M

theorem unpack {z : Copy o v g} (b : (cut o S t faithful).port z) :
    ∃ (p : u.p.F) (i : Port o u p), u.p.region.hole p ∧ z.val = .inr i.val ∧
    real o z = endpoint i ∧ v z.val = tag g p := by
  obtain ⟨z,l,r⟩ := z
  cases z with
  | inl x => exact (x.property b).elim
  | inr d =>
    obtain ⟨p,ho,e⟩ := r
    have h := unique S ext t M ((on_corner t d).symm.trans e)
    exact ⟨p,⟨d,h,l⟩,ho,rfl,rfl,e⟩

theorem close_eq : close o t = (cut o S t faithful).close := by
  funext x y c
  apply propext
  constructor
  · rintro (e|⟨p,i,j,h,rfl,rfl,q⟩)
    · exact .inl e
    exact .inr ⟨entry t h i,entry t h j,u.belongs _,u.belongs _,rfl,rfl,
      (optimum o).mpr ((Part.shortest t).mp q)⟩
  rintro (e|⟨l,r,p1,p2,rfl,rfl,q⟩)
  · exact .inl e
  obtain ⟨p,i,h,e,ei,mi⟩ := unpack S t faithful ext M p1
  obtain ⟨b,j,_,z,ej,mj⟩ := unpack S t faithful ext M p2
  have d := (optimum o).mp q
  have same := unique S ext t M (mi.symm.trans ((flat t d.1).trans mj))
  subst b
  rw [e,z] at d
  exact .inr ⟨p,i,j,h,ei.symm,ej.symm,(Part.shortest t).mpr d⟩

theorem exact_close (sx : u.inside x.val) (sy : u.inside y.val) :
    Shortest (close o t) x y c ↔ Shortest o.original x y c := by
  rw [close_eq S t faithful ext M]
  exact (cut o S t faithful).exact_close (finite o) sx sy

theorem last (sx : u.inside x.val) (sy : ¬u.inside y.val)
    (disk : v (.inl ⟨y.val,sy⟩) = tag g p)
    (best : Shortest o.original x y c) :
    let z : Fiber v (tag g p) := ⟨.inl ⟨y.val,sy⟩,disk.symm⟩
    (∃ (i : Port o u p) (l r : Int), Shortest o.original x (endpoint i) l ∧
      Shortest (localGraph o t p) (node t i) z r ∧ c = l+r) ∧
    (∀ (i : Port o u p) (l r : Int), Walk o.original x (endpoint i) l →
      Walk (localGraph o t p) (node t i) z r → c ≤ l+r) := by
  have h := outside_hole S t _ disk
  let z : Copy o v g := ⟨.inl ⟨y.val,sy⟩,y.property,⟨p,h,disk⟩⟩
  obtain ⟨⟨i,l,r,port,path,q,eq⟩,lo⟩ :=
    (cut o S t faithful).last_port (j:=z) (finite o) sx sy best
  constructor
  · obtain ⟨b,j,_,e,ej,mj⟩ := unpack S t faithful ext M port
    have d := (optimum o).mp q
    have same := unique S ext t M (mj.symm.trans ((flat t d.1).trans disk))
    subst b
    rw [e] at d
    exact ⟨j,l,r,by rw [←ej]; exact path,(Part.shortest t).mpr d,eq⟩
  exact fun i l r a b => lo (entry t h i) l r (u.belongs _) a (.one (Part.from_disk t b))

end Diameter.Opening
