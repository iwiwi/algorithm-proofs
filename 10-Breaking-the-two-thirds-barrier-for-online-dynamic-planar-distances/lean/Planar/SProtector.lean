module
public import Planar.SStation

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QCircuit.Layout
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Shore}
  {u : ∀ i, (a i).U} {p : ∀ i, (a i).R → Prop}
  {x y : ∀ i, (a i).R} {v : ∀ i, (a i).V}

theorem Station.report (b : G.Station a u) (m : G.Port a v) :
    G.Paid (fun i => (a i).d.certify ((a i).points (u i)) (v i)) (fun i => (a i).z^9) := by
  have w := b.area
  apply (w.unit.pad (w.points b.index) (by decide : 6 ≤ 9)).bind
  let K := G.extend (fun i => seq (fun y => nat ((a i).d.b.a.v y)) ((a i).points (u i)))
  have h : Access G K id := (Access.refl G).ext
  have r : K.NamesOn a u := ⟨w.atlas.family.code,K.here.right⟩
  exact (w.atlas.pull h).certify (x:=v) (Idx.pull m h) r (fun i y => (a i).plain _ _)
    (fun i => (a i).live _) (((w.length u).more (w.unit.le _ 9 (by decide))).pull h)

theorem Station.proofAt (b : G.Station a u) (m : G.Slot a x) :
    G.Paid (fun i => (a i).proofAt (u i) (x i)) (fun i => (a i).z^9) := by
  let v i := (a i).join (u i) ((a i).addr (x i))
  apply (b.area.join b.index (b.area.point m)).bind
  let K := G.extend (fun i => nat ((a i).d.b.a.v (v i)))
  have h : Access G K id := (Access.refl G).ext
  have w : K.Port a v := ⟨K.here.right,b.area.atlas.family.code.count _⟩
  exact (K.here.right.paid _).pair ((b.pull h).report (v:=v) w)

theorem Summary.largeData (b : G.Summary a u) :
    G.Paid (fun i => (a i).largeData (u i)) (fun i => (a i).z^11) :=
  b.loc.area.unit.times (u:=9) (v:=2) (b.loc.area.sites u) b.sites
    (fun i => (a i).proofAt (u i)) ((b.loc.pull b.sites.access).proofAt (x:=Item.x) b.sites.code)

theorem Station.coverData (b : G.Station a u) :
    G.Paid (fun i => (a i).coverData (u i)) (fun i => (a i).z^11) := by
  apply (b.area.unit.pad b.summary (by decide : 9 ≤ 11)).bind
  let K := G.extend (fun i => (a i).summary (u i))
  have h : Access G K id := (Access.refl G).ext
  have s : K.Summary a u := ⟨b.pull h,K.here.right⟩
  exact (K.here.right.paid _).pair s.largeData

structure Guard (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U) : Prop where
  loc : G.Station a u
  data : G.Fast (fun i => (a i).coverData (u i))

theorem Guard.pull (b : G.Guard a u) (h : Access G H f) :
    H.Guard (fun j => a (f j)) (fun j => u (f j)) :=
  ⟨b.loc.pull h,b.data.pull h⟩

theorem Guard.summary (b : G.Guard a u) : G.Summary a u :=
  ⟨b.loc,b.data.left⟩

theorem Guard.area (b : G.Guard a u) : G.Coast a := b.loc.area
theorem Guard.sites (b : G.Guard a u) : G.Sites a u := b.summary.sites

theorem Guard.info (b : G.Guard a u) (m : G.Slot a x)
    (q : ∀ i, x i ∈ (a i).sites (u i)) :
    G.Fast (fun i => (a i).proofAt (u i) (x i)) :=
  (b.data.right.get m).same (fun i => sparse.entry (a i).d.rows.inj (q i) _)

abbrev Report (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U) (v : ∀ i, (a i).V) :=
  G.ReportAt (fun i => (a i).d) (fun i => (a i).z^9) (fun i => (a i).points (u i)) v

theorem Guard.atSite (b : G.Guard a u) (m : G.Slot a x)
    (q : ∀ i, x i ∈ (a i).sites (u i)) :
    G.Report a u (fun i => (a i).join (u i) ((a i).addr (x i))) :=
  ⟨b.area.atlas,fun i => (a i).live _,(b.info m q).right⟩

theorem Guard.report (b : G.Guard a u) (m : G.Slot a x)
    (p : ∀ i, (a i).heavy (u i) (x i)) :
    G.Report a u (fun i => (a i).site (u i) (x i)) :=
  b.atSite (b.summary.delegate m) (fun i => (a i).in_sites _ _ (p i))

theorem Guard.via (b : G.Guard a u) (m : G.Slot a x)
    (p : ∀ i, (a i).heavy (u i) (x i)) :
    G.Check (fun i => (a i).via (u i) (x i)) :=
  (b.report m p).good (y:=fun i => (a i).addr (x i))
    (fun i => (a i).shown _) (b.area.point m)

theorem Guard.covered (b : G.Guard a u) : G.Checks a (fun i => (a i).covered (u i)) := by
  intro J H f x h m
  apply (b.summary.heavy h m).split
  · let k := h.comp (Access.use H (Subtype.val : {j // (a (f j)).heavy (u (f j)) (x j)} → J))
    have g := b.pull k
    let r := fun j : {j // (a (f j)).heavy (u (f j)) (x j)} => x j.val
    have y := g.via (x:=r) (m.use Subtype.val) (fun j => j.property)
    exact y.same
      (fun j => ⟨fun u => ⟨j.property,u⟩,fun u => u.2⟩)
  · exact (Check.const _ False).same (fun j => iff_of_false id (fun v => j.property v.1))

theorem Guard.price (b : G.Guard a u) (m : G.Slot a x)
    (p : ∀ i, (a i).covered (u i) (x i)) (n : G.Port a v)
    (k : ∀ i, v i ∈ (a i).points (u i)) :
    G.Idx (fun i => (a i).price (v i) ((a i).addr (x i))) := by
  have g := b.report m (fun i => (p i).1)
  have h := g.arrive (y:=v) (fun i => (a i).plain _ _ (k i)) n
  have w := g.depart (y:=fun i => (a i).addr (x i)) (fun i => (a i).shown _) (b.area.point m)
  exact (h.add w).same (fun i => ((p i).2 _ (k i)).symm)

end Planar.SCPU.Ctx
