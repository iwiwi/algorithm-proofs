module

public import Diameter.Patch

@[expose] public section

/-!
# Rebuilding a face table

A witness for the old face partition occurs only in the justification.
The algorithm runs on rotations and a per-dart hole bit.
-/

namespace Diameter.Assemble

open Planar.QCircuit Planar.QPiece Planar.QFace OrbitArray

variable {X Y V D F : Type} {G : Layout X Y} {A : Layout V D} {face : D → F}
  {ex : V → X} {ey : D → Y} {hot : D → Bool} {n h f k : Nat}
  {I : Index V n} {J : Index D h}

def Good (A : Layout V D) (hot : D → Bool) :=
  ∃ (F : Type) (face : D → F) (r : A.Region face) (n h f : Nat),
    Nonempty (A.Sphere face n h f) ∧ (∀ d, hot d ↔ r.port d)

theorem cycles (ok : Good A hot) (J : Index D h) :
    Orbits A.next (starts A.next) := by
  obtain ⟨_,_,r,_,_,_,_,_⟩ := ok
  exact J.moves (J.onto_inj r.ok.regions.onto)

theorem key (c : Naming J A.next) (o : Orbits A.next face) (d : D) :
    face (c.name d).val = face d := by
  rw [c.correct]
  exact ((o.iff _ _).mpr (member ..)).symm

theorem consistent (ok : Good A hot) (c : Naming J A.next) (d : D) :
    hot (c.name d).val = hot d := by
  obtain ⟨_,_,r,_,_,_,_,tag⟩ := ok
  apply Bool.eq_iff_iff.mpr
  rw [tag,tag,Layout.Region.port,Layout.Region.port,key c r.ok.regions]

def sphere (A : Layout V D) (I : Index V n) (J : Index D h)
    (c : Naming J A.next) (ok : Good A hot) :
    A.Sphere c.name n h c.faces.n :=
  ⟨by
    obtain ⟨_,_,r,_,_,_,_,_⟩ := ok
    exact ⟨r.ok.dual,r.ok.different,r.ok.stars,orbits c r.ok.regions,r.ok.link⟩,
    I,J,c.faces.ix,by
      obtain ⟨_,_,r,_,_,_,⟨S⟩,_⟩ := ok
      rw [c.faces.ix.equal (Planar.QFace.enum J S.faces r.ok.regions),
        I.equal S.vertices,J.equal S.darts]
      exact S.euler⟩

def equip (G : Layout X Y) (A : Layout V D) (I : Index V n) (J : Index D h)
    (start : D) (ex : V → X) (ey : D → Y)
    (hot : D → Bool) (ok : Good A hot) (inc : Embedded G A ex ey hot)
    (cap : h ≤ 2^k) : Meter (Patch G) :=
  letI : Inhabited D := ⟨start⟩
  let a := names J A.next (cycles ok J) cap
  let c := a.out
  let inv := Enumeration.inverse J A.next
  let t := Slots.store c.faces.ix (fun x => Meter.unit (hot x.val))
  let tag := Slots.atKey c.faces.ix t.out
  have same (d : D) : tag (c.name d) = hot d := by
    unfold tag t
    rw [Slots.load]
    exact consistent ok c d
  let S := sphere A I J c ok
  let r : A.Region c.name :=
    ⟨S.toValid,by obtain ⟨_,_,r,_⟩ := ok; exact r.loopless,fun x => tag x,by
      intro d off
      change ¬tag (c.name d) = true at off
      rw [same] at off
      obtain ⟨_,_,r,_,_,_,_,p⟩ := ok
      exact r.natural d (mt (p d).mpr off),
      inv.out,(Enumeration.inverse_spec J S.regions cap).1,none⟩
  let p : Piece := ⟨V,D,_,A,c.name,r,n,h,c.faces.n,S⟩
  ⟨⟨p,⟨start,tag,fun _ => Iff.rfl⟩,ex,ey,inc.congr same⟩,a.work+inv.work+t.work+10⟩

def cost (h k : Nat) := nameCost h k+Enumeration.fee h k+(2+5*h)+10

variable {start : D} {ok : Good A hot} {inc : Embedded G A ex ey hot} {cap : h ≤ 2^k}

theorem bill : (equip G A I J start ex ey hot ok inc cap).work ≤ cost h k := by
  letI : Inhabited D := ⟨start⟩
  let c := (names J A.next (cycles ok J) cap).out
  have bound : c.faces.n ≤ h := by
    rw [c.faces.ix.equal (J.subtype (fun d => label J A.next d = d))]
    exact J.bound _
  have pay := Slots.cost c.faces.ix (g:=fun x => Meter.unit (hot x.val))
    (k:=1) (fun _ => Nat.le_refl _)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (names_cost _ _ _ _) (Enumeration.inverse_spec J (cycles ok J) cap).2)
    (Nat.le_trans pay (by omega))) _

theorem flag (d : D) : (equip G A I J start ex ey hot ok inc cap).out.s.port d = hot d := by
  letI : Inhabited D := ⟨start⟩
  let c := (names J A.next (cycles ok J) cap).out
  change Slots.atKey c.faces.ix (Slots.store c.faces.ix
    (fun x => Meter.unit (hot x.val))).out (c.name d) = _
  rw [Slots.load]; exact consistent ok c d

theorem marks {n' h' f' : Nat} (S : A.Sphere face n' h' f') (r : A.Region face)
    (tag : ∀ d, hot d ↔ r.port d) :
    (equip G A I J start ex ey hot ok inc cap).out.p.marks = S.darts.count r.port := by
  let u := (equip G A I J start ex ey hot ok inc cap).out
  have same : u.p.region.port = r.port := by
    funext d
    apply propext
    rw [←u.s.marked]
    exact (iff_of_eq (congrArg (· = true) (flag d))).trans (tag d)
  change J.count u.p.region.port = _
  rw [same,J.equal_count S.darts]

theorem holes {n' h' f' : Nat} (S : A.Sphere face n' h' f') (r : A.Region face)
    (tag : ∀ d, hot d ↔ r.port d) :
    (equip G A I J start ex ey hot ok inc cap).out.p.holes ≤ S.faces.count r.hole := by
  let u := (equip G A I J start ex ey hot ok inc cap).out
  apply u.p.G.faces.image_bound S.faces (fun x => face x.val)
  · intro x hx
    obtain ⟨d,rfl⟩ := u.p.G.regions.full x
    letI : Inhabited D := ⟨start⟩
    let c := (names J A.next (cycles ok J) cap).out
    change r.hole (face (c.name d).val)
    rw [key c S.regions d]
    apply (tag _).mp
    rw [←flag (G:=G) (I:=I) (J:=J) (ok:=ok) (start:=start) (cap:=cap) (inc:=inc) d]
    exact (u.s.marked d).mpr hx
  intro x y e
  exact Subtype.ext (x.property.symm.trans (((agree J S.regions _ _).mpr e).trans y.property))

end Diameter.Assemble
