module

public import Diameter.RimOrder

@[expose] public section

/-!
# Computing all the labels of a cut map

The only graph data in the sphere are the incidence indices. The
function assembling them from an unlabelled input appears in Initial.
-/

namespace Diameter.Opening

open Planar.QCircuit Islands Growth

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k : Nat}

def space (n h f k : Nat) := 6*(n+h+f+1) < 2^k

structure Gallery (u : Patch G) (face : Y → F) (n : Nat) where
  ext : Enumeration (Outside u)
  a : Atlas u
  parts : Coloring a.model (Atlas.region u face) (n-u.p.n+u.p.h)

namespace Gallery

variable (S : G.Sphere face n h f) (r : Gallery u face n)
  {op : space n h f k} {p : u.p.F}

def build (u : Patch G) (S : G.Sphere face n h f) (op : space n h f k) :
    Meter (Gallery u face n) :=
  letI : Inhabited (Edge u) := ⟨.inr u.s.start⟩
  have j := dart_bound u S.darts
  have i := u.p.faces
  have z : 6*(n+h+f+1) < 2^k := op
  let e := outside u S.vertices (k:=k) (by omega)
  let a := locate u S.darts S.toValid (k:=k) (by omega)
  let t := color a.out.model (Atlas.region u face) (pointIndex u S.vertices e.out)
    (darts u S.darts) (faces u S.faces) k (a.out.system S.toValid S.darts)
    (by omega) (by omega)
  ⟨⟨e.out,a.out,t.out⟩,e.work+a.work+t.work+7⟩

def fee (u : Patch G) (n h f k : Nat) :=
  outerCost u.p.n n k + locateCost u.p.h h k +
    colorCost (n-u.p.n+u.p.h) (h+u.p.h) (f+u.p.f) k + 7

theorem cost (op : space n h f k) :
    (build u S op).work ≤ fee u n h f k := by
  letI : Inhabited (Edge u) := ⟨.inr u.s.start⟩
  unfold build
  dsimp only
  apply Nat.add_le_add_right
  apply Nat.add_le_add (Nat.add_le_add (outside_cost ..) (locate_cost ..))
  apply color_cost

abbrev Part (p : u.p.F) := SectionAt r.a.model r.parts.v r.parts.g (tag r.parts.g p)

def split (S : G.Sphere face n h f) (r : Gallery u face n) (p : u.p.F)
    (op : space n h f k) : Meter (r.Part p) :=
  have j := dart_bound u S.darts
  have i := u.p.faces
  Islands.select r.a.model (pointIndex u S.vertices r.ext)
    (darts u S.darts) (faces u S.faces) r.parts.v r.parts.g
    (tag r.parts.g p) (k:=k) (by unfold space at op; omega)

def splitFee (u : Patch G) (n h f k : Nat) := Enumeration.fee (n-u.p.n+u.p.h) k +
    Enumeration.fee (h+u.p.h) k + Enumeration.fee (f+u.p.f) k + 3

theorem split_cost (op : space n h f k) :
    (split S r p op).work ≤ splitFee u n h f k := by
  unfold split
  apply select_cost

def sphere (s : r.Part p) := disk S r.ext r.parts.ok (Index.fin _) p s

include S in
theorem sizes (s : r.Part p) : s.vertices.n ≤ n+h ∧ s.darts.n ≤ h+h ∧ s.faces.n ≤ f+h := by
  have j := dart_bound u S.darts
  have i := u.p.faces
  have s1 : s.vertices.n ≤ n-u.p.n+u.p.h :=
    Nat.le_trans (Nat.le_of_eq (s.vertices.ix.equal ((pointIndex u S.vertices r.ext).subtype _)))
      (Index.bound ..)
  have s2 : s.darts.n ≤ h+u.p.h :=
    Nat.le_trans (Nat.le_of_eq (s.darts.ix.equal ((darts u S.darts).subtype _)))
      (Index.bound ..)
  have s3 : s.faces.n ≤ f+u.p.f :=
    Nat.le_trans (Nat.le_of_eq (s.faces.ix.equal ((faces u S.faces).subtype _)))
      (Index.bound ..)
  omega

set_option maxHeartbeats 500000 in
include S in
theorem linear {H : Nat} (big : n+h+f+1 ≤ H) :
    fee u n h f k + splitFee u n h f k ≤ base k ^ 36 * H := by
  have j := dart_bound u S.darts
  have i := u.p.faces
  have pos : 0 < H := by omega
  have c : n ≤ H := by omega
  have d : h ≤ H := by omega
  have e : f ≤ H := by omega
  have v : u.p.n ≤ H := Nat.le_trans u.p.vertices (by omega)
  have y : u.p.h ≤ H := by omega
  have z : u.p.f ≤ H := by omega
  have a : n-u.p.n ≤ H := by omega
  simp only [fee,outerCost,locateCost,Injection.fee,OrbitArray.roundsCost,colorCost,splitFee,
    Enumeration.fee,Components.charge,Seeded.fee]
  apply Growth.expand
  · linear_count
  decide

end Gallery
end Diameter.Opening
