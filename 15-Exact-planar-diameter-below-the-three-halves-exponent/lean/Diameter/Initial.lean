module

public import Diameter.Hierarchy

@[expose] public section

/-!
# Starting with just the incidence arrays of a triangulation

The proof of sphericity is an input promise. There is no face
table in the data passed to the algorithm.
-/

namespace Diameter.Start

open Planar.QCircuit Carve

variable {V D F : Type} {A : Layout V D} {n h k f : Nat}
  {I : Index V n} {J : Index D h} {d : D} {face : D → F}

structure Legal (A : Layout V D) : Prop where
  sphere : ∃ (F : Type) (face : D → F) (n h f : Nat), Nonempty (A.Sphere face n h f)
  simple : A.Loopless
  tri : A.Tri

theorem Legal.good (p : Legal A) : Assemble.Good A (fun _ => false) := by
  obtain ⟨F,a,n,h,f,⟨S⟩⟩ := p.sphere
  exact ⟨F,a,Layout.beginRegion S p.simple p.tri,n,h,f,⟨S⟩,fun _ => by
    change false = true ↔ False
    simp⟩

theorem sits (A : Layout V D) : Embedded A A id id (fun _ => false) :=
  ⟨fun _ _ e => e,fun _ _ e => e,fun _ => rfl,fun _ => rfl,
    fun _ => .hit ⟨_,rfl⟩,fun _ _ => rfl⟩

def start (A : Layout V D) (I : Index V n) (J : Index D h) (d : D)
    (p : Legal A) (cap : h ≤ 2^k) : Meter (Patch A) :=
  Assemble.equip A A I J d id id _ p.good (sits A) cap

variable {p : Legal A}
section
variable {cap : h ≤ 2^k}

theorem initial_cost : (start A I J d p cap).work ≤ Assemble.cost h k := Assemble.bill

theorem full : (∀ v, (start A I J d p cap).out.inside v) ∧
    (∀ e, (start A I J d p cap).out.kept e) :=
  ⟨fun v => ⟨v,rfl⟩,fun e => ⟨e,rfl⟩⟩

theorem empty : (start A I J d p cap).out.p.marks = 0 ∧
    (start A I J d p cap).out.p.holes = 0 := by
  obtain ⟨F,a,n,h,f,⟨S⟩⟩ := p.sphere
  let r := Layout.beginRegion S p.simple p.tri
  have tag : ∀ e, false = true ↔ r.port e := by intro e; change _ ↔ False; simp
  have marks : S.darts.count r.port = 0 := S.darts.zero _ (fun _ h => h)
  have holes : S.faces.count r.hole = 0 := S.faces.zero _ (fun _ h => h)
  refine ⟨?_,Nat.eq_zero_of_le_zero ?_⟩
  · exact Eq.trans (Assemble.marks (I:=I) (J:=J) (start:=d) (inc:=sits A) (cap:=cap)
      (ok:=p.good) S r tag) marks
  exact Nat.le_trans (Assemble.holes (I:=I) (J:=J) (start:=d) (inc:=sits A) (cap:=cap)
    (ok:=p.good) S r tag) (Nat.le_of_eq holes)

end

def hierarchy (A : Layout V D) (I : Index V n) (J : Index D h) (d : D)
    (p : Legal A) (rs : List Nat) (L bits : Nat) (room : 7*h+2 < 2^bits) :
    Meter (Patch A × List (Layer A)) :=
  let u := start A I J d p (k:=bits) (by omega)
  let t := Carve.full u.out rs L bits
  ⟨(u.out,t.out),u.work+t.work+2⟩

theorem hierarchy_spec {rs : List Nat} {L : Nat} {room : 7*h+2 < 2^k}
    (seq : Decreases L h rs) (live : 1024*(rs.length*height k) < L) :
    let t := hierarchy A I J d p rs L k room
    let root := t.out.1
    Chain root L (allowance h L) k h 0 [root] rs t.out.2 ∧
    (∀ v, root.inside v) ∧ (∀ e, root.kept e) ∧ root.p.holes = 0 ∧
    t.work ≤ Assemble.cost h k+(1+rs.length*(4+layerRate k * allowance h L))+2 := by
  have c : h ≤ 2^k := by omega
  have e := empty (I:=I) (J:=J) (d:=d) (p:=p) (cap:=c)
  have q := Carve.full_spec e.1 room seq live
  have m := full (I:=I) (J:=J) (d:=d) (p:=p) (cap:=c)
  exact ⟨q.1,m.1,m.2,e.2,Nat.add_le_add_right
    (Nat.add_le_add (initial_cost (I:=I) (J:=J) (d:=d) (p:=p) (cap:=c)) q.2) _⟩

end Diameter.Start
