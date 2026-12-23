module

public import Diameter.OrderedSites

@[expose] public section

/-!
# A distance index for one opened disk

All boundary positions have versions, including the artificial positions.
Only the subsequence of genuine occurrences supplies ports.
-/

namespace Diameter.Opening

open Planar.QCircuit Islands Growth

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k : Nat} {p : u.p.F} {o : Origin G}

namespace Gallery

variable (r : Gallery u face n)

abbrev V (p : u.p.F) := Fiber r.parts.v (tag r.parts.g p)
abbrev D (p : u.p.F) := Dart r.a.model r.parts.v (tag r.parts.g p)
abbrev map (p : u.p.F) := r.parts.ok.home (tag r.parts.g p)
abbrev label (p : u.p.F) := r.parts.ok.label (tag r.parts.g p)
abbrev graph (o : Origin G) (p : u.p.F) := localGraph o r.parts.ok p

def edge (o : Origin G) (d : r.D p) := Opening.Part.cost o.w d

end Gallery

variable {r : Gallery u face n}

structure Panel (r : Gallery u face n) (o : Origin G) (p : u.p.F) (k : Nat) where
  sectionAt : r.Part p
  rim : Rim u p
  sites : Sites o rim
  z : Multiple.Index (r.V p) (r.D p)
  data : Cofacial.Correct (r.map p) (r.edge o) rim.m
    (rim.listing r.parts.ok).point k z
  num : z.changes.length ≤ Cofacial.limit sectionAt.darts.n rim.m k

namespace Panel

variable (S : G.Sphere face n h f) (l : Panel r o p k)

def query (i : Port o u p) (x : r.V p) : Meter Int :=
  l.z.query (l.rim.rank i) x

theorem shortest (i : Port o u p) (x : r.V p) :
    Shortest (r.graph o p) (node r.parts.ok i) x (l.query i x).out := by
  have e := l.data.shortest _ (l.rim.small i) x
  rw [l.rim.point] at e
  exact e

theorem price (i : Port o u p) (x : r.V p) :
    (l.query i x).work ≤ Cofacial.price k :=
  l.data.cost _ (l.rim.small i) _

def build (S : G.Sphere face n h f) (r : Gallery u face n) (o : Origin G)
    (p : u.p.F) (op : space n h f k) : Meter (Panel r o p k) :=
  have b := dart_bound u S.darts
  have sp : 6*(n+h+f+1) < 2^k := op
  let s := Gallery.split S r p op
  let j := Rim.make u p (k:=k) (by omega)
  have small := j.out.bound
  let w := Sites.make o j.out (k:=k) (by omega)
  let L := j.out.listing r.parts.ok
  letI : Inhabited (r.D p) := ⟨L.first⟩
  letI : Inhabited (r.V p) := ⟨(r.map p).vertex L.first⟩
  letI := Enumeration.equal s.out.darts.ix
  let z := Cofacial.build (r.map p) s.out.vertices.ix s.out.darts.ix
    (r.edge o) L.first (Attach.select L) k
  have t := Gallery.sizes S r s.out
  have ok := Cofacial.build_spec (Gallery.sphere S r s.out) L (w:=r.edge o)
    (fun e => positive o.pos e.val) j.out.pos (k:=k) (by omega) (by omega)
  ⟨⟨s.out,j.out,w.out,z.out,ok.1,ok.2.1⟩,s.work+j.work+w.work+z.work+8⟩

def fee (l : Panel r o p k) (n h f : Nat) :=
  Gallery.splitFee u n h f k + Rim.fee u.p.h k +
    (Enumeration.fee l.rim.m k+2) + Cofacial.fee l.sectionAt.vertices.n
      l.sectionAt.darts.n l.rim.m k + 8

theorem cost (op : space n h f k) :
    let l := build S r o p op
    l.work ≤ fee l.out n h f := by
  have b := dart_bound u S.darts
  have sp : 6*(n+h+f+1) < 2^k := op
  let s := Gallery.split S r p op
  let j := Rim.make u p (k:=k) (by omega)
  have small := j.out.bound
  let L := j.out.listing r.parts.ok
  letI : Inhabited (r.D p) := ⟨L.first⟩
  letI : Inhabited (r.V p) := ⟨(r.map p).vertex L.first⟩
  letI := Enumeration.equal s.out.darts.ix
  have t := Gallery.sizes S r s.out
  have ok := Cofacial.build_spec (Gallery.sphere S r s.out) L (w:=r.edge o)
    (fun e => positive o.pos e.val) j.out.pos (k:=k) (by omega) (by omega)
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Gallery.split_cost S r op)
      (Rim.cost u p (k:=k) (by omega))) (Sites.cost o j.out (k:=k) (by omega))) ok.2.2) _

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
include S in
theorem linear {H : Nat} (big : n+h+f+1 ≤ H) :
    fee l n h f ≤ base k ^ 48 * H := by
  obtain ⟨v,d,_⟩ := Gallery.sizes S r l.sectionAt
  have j := dart_bound u S.darts
  have i := u.p.faces
  have pos : 0 < H := by omega
  have c : n ≤ H := by omega
  have x : h ≤ H := by omega
  have e : f ≤ H := by omega
  have y : u.p.h ≤ H := by omega
  have z : u.p.f ≤ H := by omega
  have a : n-u.p.n ≤ H := by omega
  have q : l.rim.m ≤ H := Nat.le_trans l.rim.bound y
  have l1 : l.sectionAt.vertices.n ≤ H := by omega
  have l2 : Linear k H l.sectionAt.darts.n 1 :=
    Nat.le_trans (show l.sectionAt.darts.n ≤ 2*H by omega)
      (Nat.mul_le_mul_right _ (Scalar.lit (k:=k) (by decide : 2 ≤ 1024)))
  simp only [fee,Gallery.splitFee,Rim.fee,CycleOrder.fee,Enumeration.fee,
    Cofacial.limit,Cofacial.fee,Multiple.size,Multiple.cost,Multiple.fee,
    Multiple.searchFee,Sort.budget]
  apply Growth.expand
  · linear_count
  decide

end Panel
end Diameter.Opening
