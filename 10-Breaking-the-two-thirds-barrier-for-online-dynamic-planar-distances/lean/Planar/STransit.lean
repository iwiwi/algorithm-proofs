module
public import Planar.SOverlay

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit Credit QPiece
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {b : I → Overlay}
    {e : ∀ i, (b i).a.D} {j : ∀ i, (b i).a.F} {i : I → Nat}
    {x y : ∀ i, (b i).a.V}

structure Transit (G : Ctx I) (b : I → Overlay) : Prop where
  zone : G.Sector (fun i => (b i).a)
  current : G.OpenMap (fun i => (b i).now) (fun i => (b i).z^9)
  marks : G.Roster (A:=fun i => (b i).a.V) (fun i => (b i).d.b.a.v)
    (fun i => (b i).d.b.a.marks)
  sites : G.Roster (A:=fun i => (b i).a.D) (fun i => (b i).key) (fun i => (b i).L)
  info : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃e : ∀ l, (b (f l)).a.D⦄,
    Access G H f → H.Idx (fun l => (b (f l)).key (e l)) →
      H.Idx (fun l => (b (f l)).d.b.a.v ((b (f l)).tail (e l))) ∧
      H.Idx (fun l => (b (f l)).d.b.a.v ((b (f l)).tip (e l))) ∧
      H.Idx (fun l => (b (f l)).weight (e l))

theorem Transit.pull (t : G.Transit b) (h : Access G H f) : H.Transit (fun i => b (f i)) :=
  ⟨t.zone.pull h,t.current.pull h,t.marks.pull h,t.sites.pull h,
   fun ⦃_ _ _ _⦄ k => t.info (h.comp k)⟩

theorem Transit.few (_ : G.Transit b) :
    G.Bound (fun i => (b i).L.length) (fun i => (b i).z^2) := Bound.le G fun i => (b i).few

theorem Transit.targets (t : G.Transit b) :
    G.Bound (fun i => (b i).d.b.a.marks.length) (fun i => (b i).z^8) := by
  apply t.zone.marks.shrink
  intro i
  rw [←(b i).d.b.p.G.vertices.count_list (b i).d.b.a.unique (b i).d.b.a.active]
  exact (b i).d.b.p.visible

theorem Transit.cap (t : G.Transit b) : G.Idx (fun i => (b i).cap) :=
  t.current.ceiling.add t.current.ceiling

theorem Transit.site (t : G.Transit b) (k : G.Idx (fun i => (b i).key (e i))) :
    G.Paid (fun i => (b i).site (e i)) (fun i => (b i).z^9) := by
  have q := t.info (e:=e) (Access.refl G) k
  have u := t.zone.atlas.into (x:=fun i => (b i).tail (e i)) q.1
  have v := t.current.outOf (d:=fun i => (b i).now) (x:=fun i => (b i).tip (e i)) q.2.1
  exact u.pair v

theorem Transit.build (t : G.Transit b) :
    G.Paid (fun i => (b i).sites) (fun i => (b i).z^11) := by
  have u := t.sites
  have v := (t.pull u.access).site (e:=fun l => l.x) u.code
  exact t.zone.unit.times (u:=9) t.few u (fun i => (b i).site) v

structure Stops (G : Ctx I) (b : I → Overlay) : Prop where
  area : G.Transit b
  data : G.Fast (fun i => (b i).sites)

theorem Stops.pull (t : G.Stops b) (h : Access G H f) : H.Stops (fun i => b (f i)) :=
  ⟨t.area.pull h,t.data.pull h⟩

theorem Stops.site (t : G.Stops b) (k : G.Idx (fun i => (b i).key (e i)))
    (q : ∀ i, e i ∈ (b i).L) : G.Fast (fun i => (b i).site (e i)) :=
  (t.data.get k).same (fun i => sparse.entry (b i).one (q i) _)

theorem Stops.offset (t : G.Stops b) (k : G.Idx (fun i => (b i).key (e i)))
    (q : ∀ i, e i ∈ (b i).L) (v : G.Idx (fun i => (b i).d.b.a.v (y i)))
    (w : ∀ i, (b i).d.b.p.active (y i)) :
    G.Idx (fun i => (b i).offset (y i) (e i)) := by
  have r := t.area.info (e:=e) (Access.refl _) k
  have h := t.area.current.family.depart (d:=fun i => (b i).now) (x:=fun i => (b i).tip (e i)) (y:=y)
    (t.site (e:=e) k q).right (fun i => (b i).now.port (w i)) v
  exact r.2.2.add h

theorem Stops.arrive (t : G.Stops b) (k : G.Idx (fun i => (b i).key (e i)))
    (q : ∀ i, e i ∈ (b i).L) (v : G.Idx (fun i => (b i).d.b.a.v (x i)))
    (w : ∀ i, (b i).d.b.p.active (x i)) :
    G.Idx (fun i => (b i).hi (x i) ((b i).tail (e i))) :=
  t.area.zone.atlas.family.arrive (x:=fun i => (b i).tail (e i)) (y:=x)
    (t.site (e:=e) k q).left (fun i => (b i).d.port (w i)) v

abbrev FaceOf (G : Ctx I) (b : I → Overlay) (j : ∀ i, (b i).a.F) :=
  G.HoleAt (fun i => (b i).a) j

theorem Transit.count (t : G.Transit b) (m : G.FaceOf b j) :
    G.Idx (fun i => (b i).n (j i)) :=
  t.zone.survey.rim (j:=fun i => (j i).val) (Access.refl G) (fun i => (j i).property) m

theorem Stops.score (t : G.Stops b) (m : G.FaceOf b j)
    (k : G.Idx (fun i => (b i).key (e i))) (q : ∀ i, e i ∈ (b i).L) (s : G.Idx i) :
    G.Idx (fun l => (b l).score (j l) (i l) (e l)) := by
  refine ⟨(Check.lt s (t.area.count (j:=j) m)).sides ?_ ?_,
    t.area.cap.2.mono (fun l => ((b l).profile (j l)).bounded _ _ (q l))⟩
  · have h := Access.use G (Subtype.val : {l // i l < (b l).n (j l)} → I)
    have p := (t.area.zone.survey.pull h).point (f:=id)
      (j:=fun l : {l // i l < (b l).n (j l)} => (j l.val).val) (Access.refl _)
      (fun l => (j l.val).property) (Idx.pull m h) (s.pull h) (fun l => l.property)
    have r := @Stops.arrive {l // i l < (b l).n (j l)} _ (fun l => b l.val)
      (fun l => e l.val) (fun l => ((b l.val).line (j l.val)).point (i l.val)) (t.pull h) (k.pull h)
      (fun l => q l.val) p (fun l => (b l.val).d.b.a.marked _ (j l.val).property l.property)
    exact r.1.same (fun l => by dsimp only;rw [Overlay.score,ite_eq_left l.property])
  · exact (Idx.const _ 0).1.same (fun l => by dsimp only;rw [Overlay.score,ite_eq_right l.property])

theorem Stops.profile (t : G.Stops b) (m : G.FaceOf b j) :
    G.Basis (fun i => (b i).profile (j i)) :=
  ⟨t.area.sites,t.area.count (j:=j) m,t.area.cap,
    fun ⦃_ _ f e _⦄ h q k s =>
      (t.pull h).score (j:=fun l => j (f l)) (e:=e) (Idx.pull m h) k q s⟩

end Planar.SCPU.Ctx
