module

public import Diameter.FillGaps

@[expose] public section

namespace Diameter.Opening

open Planar.QCircuit Islands Fan Cycles

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m k : Nat} {r : Gallery u face n} {p : u.p.F} {o : Origin G}

namespace Rim

variable (j : Rim u p)

theorem rotate (x : Fin j.m) : Occ.prev (j.ix.val x) = j.ix.val (step x) := by
  have a : Orbits Occ.prev (fun _ : Occ u p => ()) :=
    ⟨fun _ => ⟨j.first,rfl⟩,fun d e => ⟨fun _ => Occ.cyclic _ _ d e,fun _ => rfl⟩⟩
  have order : CycleRanks.Ranks Occ.prev (fun _ : Occ u p => ()) (code j.ix) :=
    fun _ => ⟨j.first,rfl,fun x _ => j.ordered x⟩
  have h := CycleRanks.step j.ix a order (j.ix.val x)
  have num : j.ix.count (fun _ => () = ()) = j.m := by simp [Index.everything]
  rw [num,code,code,j.ix.right] at h
  apply j.ix.inj
  rw [j.ix.right]
  exact Fin.ext h

variable (r : Gallery u face n)

def atRim (x : Fin j.m) : r.D p := Occ.edge r.parts.ok (j.ix.val x)

theorem one (x y : Fin j.m) (e : j.atRim r x = j.atRim r y) : x = y := by
  have eq := congrArg j.ix.key (Occ.edge_inj r.parts.ok _ _ e)
  rwa [j.ix.right,j.ix.right] at eq

theorem covers (d : r.D p) : r.label p d = outer r p ↔ ∃ x, j.atRim r x = d := by
  constructor
  · intro e
    have eq : Atlas.region u face d.val = .inr p := congrArg Subtype.val e
    cases h : d.val with
    | inl y => rw [h] at eq; contradiction
    | inr a =>
      rw [h] at eq
      have a1 : u.p.face a = p := Sum.inr.inj eq
      let b : Occ u p := ⟨u.p.A.next a,(u.p.G.regions.fixed a).trans a1⟩
      refine ⟨j.ix.key b,Subtype.ext ?_⟩
      rw [atRim,j.ix.left,h]
      exact congrArg Sum.inr (u.p.region.inv.left _)
  rintro ⟨x,rfl⟩
  exact Subtype.ext (Occ.edge_face r.parts.ok _)

theorem rotate_at (x : Fin j.m) :
    (r.map p).next (j.atRim r x) = j.atRim r (step x) := by
  rw [atRim,atRim,←j.rotate,Occ.edge_next]

end Rim

namespace Panel

variable (l : Panel r o p k)

def place : Cuts.Placement l.sites.b l.rim.m where
  put i := ⟨l.rim.rank (l.sites.ix.val i),l.rim.small _⟩
  inc := l.sites.inc

def boundary (x : Fin l.rim.m) := l.rim.atRim r x

theorem marked (i : Fin l.sites.b) :
    (r.map p).vertex (l.boundary (l.place.put i)) =
      node r.parts.ok (l.sites.ix.val i) := by
  have eq := l.rim.point r.parts.ok (l.sites.ix.val i)
  change (r.map p).vertex (Occ.edge r.parts.ok (l.rim.get _)) = _ at eq
  rw [Rim.get,dite_eq_left (l.rim.small _)] at eq
  exact eq

structure Decorated (l : Panel r o p k) (m : Nat) where
  t : Strip (r.D p) (Fin l.rim.m) m
  ok : Proper t (r.map p) (r.label p) (outer r p)
  attached : ∀ x, t.edge x = l.boundary x

def putRing (a : Cuts l.sites.b m) (lim : m < 2^k) (cap : l.sectionAt.darts.n ≤ 2^k) :
    Meter (Decorated l m) :=
  let b := (l.place.fill a).store lim
  let z := Injection.inverse (Index.fin l.rim.m) l.sectionAt.darts.ix l.boundary
  have hit := (Injection.inverse_spec (l.rim.one r)
    (Index.fin l.rim.m) l.sectionAt.darts.ix cap).1
  let t : Strip (r.D p) (Fin l.rim.m) m :=
    ⟨l.boundary,z.out,step,prior,b.out.owner,b.out.turn,(l.place.fill a).hi⟩
  have ok : Proper t (r.map p) (r.label p) (outer r p) :=
    ⟨a.pos,fun d => (l.rim.covers r d).trans (exists_congr (fun x => (hit d x).symm)),
      hit,l.rim.rotate_at r,⟨prior_step,step_prior⟩,b.out.same,b.out.boundary,b.out.endAt⟩
  ⟨⟨t,ok,fun _ => rfl⟩,b.work+z.work+6⟩

def putFee (l d k : Nat) := Cuts.fee l k + Injection.fee l d k + 6

theorem putSpec {a : Cuts l.sites.b m} (d : Cuts.Table a)
    (lim : m < 2^k) (cap : l.sectionAt.darts.n ≤ 2^k) :
    let z := l.putRing a lim cap
    (∀ x, z.out.t.owner (l.place.put x) = d.owner x) ∧
      z.work ≤ putFee l.rim.m l.sectionAt.darts.n k :=
  ⟨l.place.owner a d ((l.place.fill a).store lim).out,
    Nat.add_le_add_right (Nat.add_le_add ((l.place.fill a).cost lim)
      (Injection.inverse_spec (l.rim.one r) _ _ cap).2) _⟩

end Panel
end Diameter.Opening
