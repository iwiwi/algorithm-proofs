module

public import Diameter.Gallery

@[expose] public section

namespace Diameter.Enumeration

open Planar.QCircuit Cycles

variable {X : Type} {n k : Nat} {P : X → Prop}

theorem ordered (I : Index X n) (test : X → Bool) (ok : ∀ x, test x ↔ P x)
    (cap : n ≤ 2^k) :
    let t := (filtered I test ok cap).out
    t.ix.list.Pairwise (fun x y => code I x.val < code I y.val) := by
  have inc : I.list.Pairwise (fun x y => code I x < code I y) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp [Index.list,code,I.right,lt]
  let t := (filtered I test ok cap).out
  have same : t.ix.list.map Subtype.val = I.list.filter test := by
    apply List.ext_getElem
    · rw [List.length_map,t.ix.length]
      simp [t,filtered]
    intro i hi hj
    rw [List.getElem_map]
    simp only [Index.list,List.getElem_ofFn]
    exact List.getElem_toArray (xs:=I.list.filter test) (i:=i) (by simpa using hj)
  apply (List.pairwise_map (f:=Subtype.val) (R:=fun x y => code I x < code I y)).mp
  rw [same]
  exact inc.filter test

end Diameter.Enumeration

namespace Diameter.Opening

open Planar.QCircuit Islands Cycles

variable {X Y F : Type} {G : Layout X Y} {u : Patch G}
  {k : Nat} {p : u.p.F} {o : Origin G} {r : Rim u p}

structure Sites (o : Origin G) (r : Rim u p) where
  b : Nat
  ix : Index (Port o u p) b
  sorted : ix.list.Pairwise (fun x y => r.rank x < r.rank y)

namespace Sites

def real (o : Origin G) (d : Occ u p) := o.point (G.vertex (u.dart d.val))

abbrev Mark (o : Origin G) (u : Patch G) (p : u.p.F) := {d : Occ u p // real o d}

def drop (x : Mark o u p) : Port o u p := ⟨x.val.val,x.val.property,x.property⟩

def raise (x : Port o u p) : Mark o u p := ⟨⟨x.val,x.property.1⟩,x.property.2⟩

def transport {m : Nat} (I : Index (Mark o u p) m) : Index (Port o u p) m where
  key i := I.key (raise i)
  val j := drop (I.val j)
  left i := congrArg drop (I.left (raise i))
  right j := I.right j

theorem transport_list {m : Nat} (I : Index (Mark o u p) m) :
    (transport I).list = I.list.map drop := by
  simp [Index.list,List.map_ofFn,transport,Function.comp_def]

def make (o : Origin G) (r : Rim u p) (cap : r.m ≤ 2^k) : Meter (Sites o r) :=
  let a := Enumeration.filtered r.ix (real o) (P:=fun d => real o d) (fun _ => Iff.rfl) cap
  let J := transport a.out.ix
  have ord : J.list.Pairwise (fun x y => r.rank x < r.rank y) := by
    unfold J
    rw [transport_list,List.pairwise_map]
    exact Enumeration.ordered r.ix (real o) (fun _ => Iff.rfl) cap
  ⟨⟨a.out.n,J,ord⟩,a.work+2⟩

theorem cost (o : Origin G) (r : Rim u p) (cap : r.m ≤ 2^k) :
    (make o r cap).work ≤ Enumeration.fee r.m k + 2 :=
  Nat.add_le_add_right (Enumeration.filtered_cost ..) _

variable (s : Sites o r)

theorem bound : s.b ≤ r.m := by
  have e := s.ix.image_bound r.ix (P:=fun _ => True) (Q:=fun _ => True)
    (fun x => ⟨x.val,x.property.1⟩) (fun _ _ => trivial)
    (fun _ _ h => Subtype.ext (congrArg (fun z : Occ u p => z.val) h))
  rwa [Index.everything,Index.everything] at e

theorem inc (i j : Fin s.b) (lt : i.val < j.val) :
    r.rank (s.ix.val i) < r.rank (s.ix.val j) := by
  have e := List.pairwise_iff_getElem.mp s.sorted i.val j.val
    (by rw [s.ix.length];exact i.isLt) (by rw [s.ix.length]; exact j.isLt) lt
  simpa [Index.list] using e

end Sites
end Diameter.Opening
