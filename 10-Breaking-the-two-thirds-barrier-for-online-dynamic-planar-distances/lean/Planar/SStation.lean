module
public import Planar.SCoast

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QCircuit.Layout Credit
open scoped Classical

namespace Shore
variable (a : Shore) (u : a.U)
def ends := pair (a.d.outOf (a.left u)) (a.d.outOf (a.right u))
def allocation (p : a.R → Prop) := a.d.rows.allot (a.keyAt u) p a.H
def summary := pair (a.ends u) (a.allocation u (fun _ => False))
def proofAt (x : a.R) := pair (nat (a.d.b.a.v (a.join u (a.addr x))))
  (a.d.certify (a.points u) (a.join u (a.addr x)))
def largeData := sparse a.d.rows.key (a.proofAt u) (a.sites u)
def coverData := pair (a.summary u) (a.largeData u)

theorem left_mem : a.left u ∈ a.points u := a.point_mem _ _ (a.B.at_lo _)
theorem right_mem : a.right u ∈ a.points u := a.point_mem _ _ (a.B.at_hi _)
theorem shown (x : a.R) : a.d.plain (a.addr x) := a.d.C.shown _
end Shore

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Shore}
  {u : ∀ i, (a i).U} {p : ∀ i, (a i).R → Prop}
  {x : ∀ i, (a i).R} {v : ∀ i, (a i).V}

structure Station (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U) : Prop where
  area : G.Coast a
  index : G.Source a u

theorem Station.pull (b : G.Station a u) (h : Access G H f) :
    H.Station (fun j => a (f j)) (fun j => u (f j)) :=
  ⟨b.area.pull h,Idx.pull b.index h⟩

theorem Station.ends (b : G.Station a u) :
    G.Paid (fun i => (a i).ends (u i)) (fun i => (a i).z^9) :=
  (b.area.atlas.outOf (x:=fun i => (a i).left (u i)) (b.area.left b.index)).pair
    (b.area.atlas.outOf (x:=fun i => (a i).right (u i)) (b.area.right b.index))

structure Ends (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U) : Prop where
  loc : G.Station a u
  data : G.Fast (fun i => (a i).ends (u i))

theorem Ends.pull (b : G.Ends a u) (h : Access G H f) :
    H.Ends (fun j => a (f j)) (fun j => u (f j)) :=
  ⟨b.loc.pull h,b.data.pull h⟩

theorem Ends.left (b : G.Ends a u) (m : G.Slot a x) :
    G.Idx (fun i => (a i).price ((a i).left (u i)) ((a i).addr (x i))) :=
  b.loc.area.atlas.family.depart (x:=fun i => (a i).left (u i))
    (y:=fun i => (a i).addr (x i)) b.data.left (fun i => (a i).shown _) (b.loc.area.point m)

theorem Ends.right (b : G.Ends a u) (m : G.Slot a x) :
    G.Idx (fun i => (a i).price ((a i).right (u i)) ((a i).addr (x i))) :=
  b.loc.area.atlas.family.depart (x:=fun i => (a i).right (u i))
    (y:=fun i => (a i).addr (x i)) b.data.right (fun i => (a i).shown _) (b.loc.area.point m)

theorem Ends.key (b : G.Ends a u) :
    G.Values (A:=fun i => (a i).R) (fun i => (a i).d.rows) (fun i => (a i).keyAt (u i)) := by
  intro J H f x h m
  have r := b.pull h
  exact (r.loc.area.atlas.ceiling.add (r.left (x:=x) m)).sub (r.right (x:=x) m)

theorem Ends.allocate (b : G.Ends a u) (w : G.Checks a p) :
    G.Paid (fun i => (a i).allocation (u i) (p i)) (fun i => (a i).z^9) := by
  let r := b.loc.area
  exact (r.rows.rows.allot b.key w r.quota r.rows.size.2).weaken r.count

abbrev QuotaAt (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U) (p : ∀ i, (a i).R → Prop) :=
  G.Alloc (A:=fun i => (a i).R) (fun i => (a i).d.rows)
    (fun i => (a i).keyAt (u i)) p (fun i => (a i).H)

theorem Ends.quota (b : G.Ends a u)
    (d : G.Fast (fun i => (a i).allocation (u i) (p i))) : G.QuotaAt a u p :=
  ⟨b.loc.area.rows.rows,b.key,b.loc.area.rows.size.2,b.loc.area.quota,d.left⟩

theorem Station.summary (b : G.Station a u) :
    G.Paid (fun i => (a i).summary (u i)) (fun i => (a i).z^9) := by
  apply b.ends.bind
  let K := G.extend (fun i => (a i).ends (u i))
  have h : Access G K id := (Access.refl G).ext
  have c : K.Ends a u := ⟨b.pull h,K.here.right⟩
  exact (K.here.right.paid _).pair (c.allocate (p:=fun _ _ => False)
    (fun ⦃_ _ _ _⦄ _ _ => Check.const _ False))

structure Summary (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U) : Prop where
  loc : G.Station a u
  data : G.Fast (fun i => (a i).summary (u i))

theorem Summary.pull (b : G.Summary a u) (h : Access G H f) :
    H.Summary (fun j => a (f j)) (fun j => u (f j)) :=
  ⟨b.loc.pull h,b.data.pull h⟩

theorem Summary.ends (b : G.Summary a u) : G.Ends a u := ⟨b.loc,b.data.left⟩

theorem Summary.quota (b : G.Summary a u) : G.QuotaAt a u (fun _ _ => False) :=
  b.ends.quota b.data.right

theorem Summary.heavy (b : G.Summary a u) : G.Checks a (fun i => (a i).heavy (u i)) :=
  b.quota.heavy

theorem Summary.delegate (b : G.Summary a u) (m : G.Slot a x) :
    G.Slot a (fun i => (a i).sample (u i) (x i)) := b.quota.delegate m

abbrev Sites (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U) :=
  G.Roster (A:=fun i => (a i).R) (fun i => (a i).d.rows.key) (fun i => (a i).sites (u i))

theorem Summary.sites (b : G.Summary a u) : G.Sites a u :=
  ⟨b.loc.area.rows.rows.name,b.data.right.right⟩

end Ctx
end Planar.SCPU
