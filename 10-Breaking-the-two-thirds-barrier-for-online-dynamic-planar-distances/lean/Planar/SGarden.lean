module
public import Planar.SFarm

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QFast QMinimum
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {b : I → Pane}
  {w : ∀ i, (b i).V → Nat} {p : ∀ i, (b i).V → Prop} {q : I → Key → Bool}
  {j k c : I → Nat} {v : ∀ i, (b i).V}

structure Binder (G : Ctx I) (b : I → Pane) : Prop where
  data : G.Printed b
  rep : G.Fast (fun i => (b i).binder)

abbrev InPane (G : Ctx I) (b : I → Pane) (v : ∀ i, (b i).V) :=
  G.Idx (fun i => (b i).a.v (v i))

def Active (G : Ctx I) (b : I → Pane) (p : ∀ i, (b i).V → Prop) :=
  ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃v : ∀ j, (b (f j)).V⦄, Access G H f →
    (∀ j, (b (f j)).p.active (v j)) → H.InPane (fun j => b (f j)) v →
    H.Check (fun j => p (f j) (v j))

structure Garden (G : Ctx I) (b : I → Pane) (w : ∀ i, (b i).V → Nat) : Prop where
  base : G.Binder b
  read : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃v : ∀ j, (b (f j)).V⦄, Access G H f →
    (∀ j, (b (f j)).p.active (v j)) → H.InPane (fun j => b (f j)) v →
    H.Idx (fun j => w (f j) (v j))

theorem Binder.pull (a : G.Binder b) (h : Access G H f) :
    H.Binder (fun j => b (f j)) := ⟨a.data.pull h,a.rep.pull h⟩

theorem Garden.pull (a : G.Garden b w) (h : Access G H f) :
    H.Garden (fun j => b (f j)) (fun j => w (f j)) :=
  ⟨a.base.pull h,fun ⦃_ _ _ _⦄ u => a.read (h.comp u)⟩

theorem Active.pull (a : G.Active b p) (h : Access G H f) :
    H.Active (fun j => b (f j)) (fun j => p (f j)) :=
  fun ⦃_ _ _ _⦄ u => a (h.comp u)

theorem Binder.catalog (a : G.Binder b) :
    G.Catalog (A:=fun i => (b i).V) (fun i => (b i).a.v) (fun i => (b i).book) :=
  a.data.catalog a.rep.left

theorem Binder.page (a : G.Binder b) (n : G.Idx j) (m : ∀ i, j i < (b i).book.count) :
    G.Sheet (A:=fun i => (b i).V) (fun i => (b i).a.v) (fun i => (b i).page (j i)) :=
  a.catalog.get (Access.refl _) n m

theorem Binder.list (a : G.Binder b) (r : G.InPane b v) :
    G.Fast (fun i => seq key ((b i).book.index (v i))) :=
  (a.rep.right.get r).same (fun i => find_directory _ _ (b i).a.inj)

theorem Binder.short (a : G.Binder b) (v : ∀ i, (b i).V) :
    G.Small (fun i => ((b i).book.index (v i)).length) :=
  a.data.fanout.le (fun i => (b i).appearances _)

theorem Garden.fee (a : G.Garden b w) (n : G.Idx j) (m : ∀ i, j i < (b i).book.count) :
    G.Grid (fun i => SCPU.Sheet.fee ((b i).page (j i)) (w i)) := by
  have u := a.base.page n m
  intro J H f r k h l t
  have v := a.read (v:=fun s => (b (f s)).point (j (f s)) (r s)) h
    (fun s => (b _).real (m _) _) (u.vertex h l)
  exact ((u.score h l t).add v.int).add (Num.const H 0)

theorem Garden.plant (a : G.Garden b w) (y : G.Active b p)
    (n : G.Idx j) (m : ∀ i, j i < (b i).book.count) :
    G.Paid (fun i => Tree.store ((b i).rowTree (w i) ((b i).paint (p i)) (j i)))
      (fun i => ((b i).page (j i)).size) := by
  have u := a.base.page n m
  have g : G.Probes (fun i l => (b i).paint (p i) (j i,l)) :=
    fun ⦃_ _ f r⦄ h l => (y (v:=fun s => (b (f s)).point (j (f s)) (r s)) h
      (fun s => (b _).real (m _) _) (u.vertex h l)).bool
  exact (Ctx.plant (a.fee n m) u.cols g u.rows.log2.increment
    (u.rows.2.log.add (Small.const G 1)) u.rows).le (fun _ => SCPU.Sheet.rows _)

theorem Garden.grow (a : G.Garden b w) (y : G.Active b p) :
    G.Paid (fun i => (b i).grove (w i) (p i)) (fun i => (b i).a.marks.length) := by
  have u := a.base.catalog.count
  have h := atPlace_access G (fun i => (b i).book.count)
  exact (atPlace_work (f:=fun i j => Tree.store ((b i).rowTree (w i) ((b i).paint (p i)) j))
    u (fun i j => ((b i).page j).size) ((a.pull h).plant (y.pull h) (atPlace_idx u.2)
      (fun j => j.below))).weaken a.base.data.build

theorem Binder.tree (a : G.Binder b) (n : G.Idx j) (m : ∀ i, j i < (b i).book.count)
    (v : G.Fast (fun i => (b i).trees (w i) (q i))) :
    G.Tr (fun i => (b i).rowTree (w i) (q i) (j i)) := by
  have u := a.page n m
  exact ⟨Fast.read (f:=fun i r => Tree.store ((b i).rowTree (w i) (q i) r))
    (n:=fun i => (b i).book.count) v n m,
    (u.rows.2.log.add (Small.const G 1)).le (fun _ => (plant_limit _ _ _ _ _ _ (Nat.zero_le _)).1),
    (u.cols.2.max u.rows.2).mono (fun _ => (plant_limit _ _ _ _ _ _ (Nat.zero_le _)).2)⟩


abbrev Places (b : I → Pane) (v : ∀ i, (b i).V) := fun i => (b i).book.index (v i)
abbrev placeCtx (G : Ctx I) (b : I → Pane) (v : ∀ i, (b i).V) :=
  G.atItem (A:=fun _ => Key) (Places b v) (fun _ => key)
abbrev Spots (b : I → Pane) (v : ∀ i, (b i).V) := Item (A:=fun _ => Key) (Places b v)

theorem Binder.access (_ : G.Binder b) (v : ∀ i, (b i).V) :
    Access G (G.placeCtx b v) Item.i := item_access ..
theorem Binder.has (_ : G.Binder b) (t : Spots b v) :
    (b t.i).book.has t.x := ((Book.mem_index ..).mp t.mem).1
theorem Binder.x (a : G.Binder b) (v : ∀ i, (b i).V) :
    (G.placeCtx b v).Idx (fun t => t.x.1) :=
  ⟨(G.placeCtx b v).here.right.left,(a.catalog.count.2.pull (a.access v)).mono
    fun t => Nat.le_of_lt (a.has t).1⟩
theorem Binder.y (a : G.Binder b) (v : ∀ i, (b i).V) :
    (G.placeCtx b v).Idx (fun t => t.x.2) :=
  ⟨(G.placeCtx b v).here.right.right,(a.catalog.volume.pull (a.access v)).mono
    fun t => key_bound (a.has t)⟩

theorem Garden.sample (a : G.Garden b w)
    (z : G.Fast (fun i => (b i).grove (w i) (p i))) (m : G.Idx c)
    (u : G.Idx j) (r : G.Idx k) (h : ∀ i, j i < (b i).book.count) :
    G.Idx (fun i => (b i).sample (w i) (p i) (c i) (j i,k i)) := by
  have s := a.base.page u h
  have y := a.base.tree (w:=w) (q:=fun i => (b i).paint (p i)) u h z
  have l := r.sub s.rows
  have e := y.pick l
  have d := a.fee u h (Access.refl _) e.num l
  exact Idx.choose ((s.rows.le r).and e.present) d.natural m

theorem Garden.cheapest (a : G.Garden b w)
    (z : G.Fast (fun i => (b i).grove (w i) (p i))) (m : G.Idx c)
    (u : G.InPane b v) :
    G.Idx (fun i => (b i).cheapest (w i) (p i) (c i) (v i)) := by
  have r := a.base
  have h := r.access v
  have q := (a.pull h).sample (p:=fun t : Spots b v => p t.i) (z.pull h) (m.pull h) (r.x v) (r.y v)
    (fun t => (r.has t).1)
  exact ⟨(reduceMin (A:=fun _ => Key) (c:=fun _ => key) (L:=Places b v)
    m (r.list u) (fun i => (b i).sample (w i) (p i) (c i)) q).quick (r.short v),
    m.2.mono (fun _ => Minimum.capped ..)⟩

end Planar.SCPU.Ctx
