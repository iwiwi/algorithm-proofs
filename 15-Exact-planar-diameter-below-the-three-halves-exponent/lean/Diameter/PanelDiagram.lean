module

public import Diameter.SparseCells

@[expose] public section

/-!
# Building all sparse diagrams on an actual opened disk

The one-time fee includes the inverse of the site injection, the
strip, all face lists, all MSSP layers, and both tree indices.
-/

namespace Diameter.Opening.Panel

open Planar.QCircuit Names

variable {X Y F U : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m k P H R : Nat} {r : Gallery u face n} {p : u.p.F} {o : Origin G}

variable (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
  (l : Panel r o p k)

def dist (y : r.V p) (i : Fin l.sites.b) := (l.query (l.sites.ix.val i) y).out

abbrev Room (m R : Nat) := Fan.Fit l.sectionAt.vertices.n l.sectionAt.darts.n
  l.sectionAt.faces.n l.rim.m m R k

structure Ready (l : Panel r o p k) (m R : Nat) : Prop where
  rim : l.rim.m ≤ 2^k
  limit : m < 2^k
  cap : l.sectionAt.darts.n ≤ 2^k
  space : l.Room m R

include S in
theorem ready {c : Cuts l.sites.b m} (space : 16*(n+h+f+1) < 2^k)
    (small : R*m ≤ 2^k) (_a : Cuts.Table c) : l.Ready m R := by
  have := dart_bound u S.darts
  have := l.rim.bound
  have := l.sites.bound
  have := c.size
  have := Gallery.sizes S r l.sectionAt
  exact ⟨by omega,by omega,by omega,⟨by omega,by omega,by omega,small⟩⟩

variable {c : Cuts l.sites.b m} (a : Cuts.Table c)
  {s : Sheets U m} {w : U → Fin l.sites.b → Int}

def diagrams (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
    (a : Cuts.Table c) (s : Sheets U m) (P H : Nat) (q : l.Ready m R) :
    Meter (U → Meter Pairs) :=
  let z := l.putRing c q.limit q.cap
  let t := Injection.inverse (Index.fin l.sites.b) (Index.fin l.rim.m) l.place.put
  let y := Fan.build (Gallery.sphere S r l.sectionAt)
    (triangulated S tri ok) z.out.ok (Index.fin l.rim.m) (r.edge o)
    (Fan.ringPrice l.sectionAt.vertices.n P H) (Fan.scene t.out a s H) q.space
  ⟨fun x => y.out (Fan.menu c s H x),z.work+t.work+y.work+12⟩

def priceAll (m R : Nat) :=
  putFee l.rim.m l.sectionAt.darts.n k+Injection.fee l.sites.b l.rim.m k+
    Fan.cost l.sectionAt.vertices.n l.sectionAt.darts.n l.sectionAt.faces.n l.rim.m m R k+12

theorem placementOne (i j : Fin l.sites.b) (eq : l.place.put i = l.place.put j) : i = j := by
  apply Fin.ext
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun gt => (Nat.ne_of_lt (l.place.inc _ _ gt)) (congrArg Fin.val eq.symm)
  exact Nat.le_of_not_gt fun lt => (Nat.ne_of_lt (l.place.inc _ _ lt)) (congrArg Fin.val eq)

theorem diagrams_spec (q : l.Ready m R) (full : Full c w R s)
    (range : Fan.Range w H) (bound : ∀ d, o.w d ≤ (P : Int)) (x : U) :
    let z := l.diagrams S tri ok a s P H q
    let y := z.out x
    z.work ≤ l.priceAll m R ∧ y.work ≤ Fan.queryCost m k ∧
    y.out.length ≤ 2*m ∧
    ∀ v : r.V p, SparseCells c y.out (fun i => w x i + l.dist v i) := by
  let z := l.putRing c q.limit q.cap
  let t := Injection.inverse (Index.fin l.sites.b) (Index.fin l.rim.m) l.place.put
  have a1 := l.putSpec a q.limit q.cap
  have a2 := Injection.inverse_spec l.placementOne
    (Index.fin l.sites.b) (Index.fin l.rim.m) q.rim
  have attached : Fan.Attached z.out.t l.place a t.out := ⟨a1.1,a2.1⟩
  let A := Gallery.sphere S r l.sectionAt
  have hi : ∀ d : r.D p, r.edge o d ≤ (P : Int) := by
    intro d
    change charge u o.w d.val ≤ _
    rw [samePrice]; exact bound _
  obtain ⟨prep,time,δ,C,correct⟩ := Fan.spec A (triangulated S tri ok) z.out.ok
    (Index.fin l.rim.m) q.space (fun e => positive o.pos e.val) hi
    (Fan.queryCheap attached x _ _ range)
    (fun j _ => Fan.layerCheap attached full _ _ j range) (Fan.matchAt attached full x H)
  refine ⟨Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a1.2 a2.2) prep) _,
    time,correct.sparse,?_⟩
  intro v
  refine Fan.sparse (y:=v) (d:=l.dist v) attached correct ?_ (z.out.ok.sphere A (Index.fin _)).toValid
  intro i
  rw [Fan.location,z.out.attached,l.marked]
  exact l.shortest _ _

end Diameter.Opening.Panel
