module
public import Planar.SSprout

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QPiece Credit
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Shore}
  {u : ∀ i, (a i).U} {p : ∀ i, (a i).R → Prop} {t k : I → Nat}
  {x : ∀ i, (a i).R}

structure Refill (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U)
    (p : ∀ i, (a i).R → Prop) (t : I → Nat) : Prop where
  old : G.Sprout a u p t
  fields : G.Fast (fun i => (a i).prep (u i) (p i))

theorem Refill.pull (b : G.Refill a u p t) (h : Access G H f) :
    H.Refill (fun j => a (f j)) (fun j => u (f j)) (fun j => p (f j)) (fun j => t (f j)) :=
  ⟨b.old.pull h,b.fields.pull h⟩

theorem Refill.guard (b : G.Refill a u p t) : G.Guard a u :=
  ⟨b.old.survivors.place,b.fields.left⟩
theorem Refill.strip (b : G.Refill a u p t) : G.Strip a u p :=
  b.guard.promote b.old.survivors.checks b.fields.right.right
theorem Refill.prom (b : G.Refill a u p t) : G.Promotion a u p := b.strip.cluster.prom
theorem Refill.new (b : G.Refill a u p t) :
    G.Checks a (fun i => (a i).fillAt (u i) (p i)) :=
  (b.guard.summary.ends.quota (p:=p) b.fields.right.left).direct

theorem Refill.extra (b : G.Refill a u p t) :
    G.Checks a (fun i => (a i).extraRows (u i) (p i)) :=
  fun ⦃_ _ _ _⦄ h m => (b.prom.warm h m).and (b.old.survivors.checks h m).neg

theorem Refill.gain (b : G.Refill a u p t) :
    G.Checks a (fun i => (a i).newRows (u i) (p i)) :=
  fun ⦃_ _ _ _⦄ h m => (b.new h m).and (b.old.survivors.checks h m).neg

theorem Refill.plan (b : G.Refill a u p t) :
    G.Paid (fun i => (a i).plan (u i) (p i)) (fun i => (a i).bill (u i) (p i) (t i)) :=
  let r := b.old.area.atlas
  let z := r.bound.more (fun i => Nat.le_trans (b.old.area.unit.le 9 11 (by decide) i)
    ((a i).setup_le (u i) (p i) (t i)))
  (b.strip.cluster.chartData.le (fun _ => Shore.charts_le ..)).pair
    (((r.family.batch b.extra).weaken z).pair ((r.family.batch b.gain).weaken z))

theorem Refill.shared (b : G.Refill a u p t) (m : G.Slot a x)
    (h : ∀ i, (a i).shared (p i) ((a i).addr (x i))) (v : G.Idx k)
    (l : ∀ i, k i < (a i).len (u i)) :
    G.Idx (fun i => (a i).price ((a i).sourceAt (u i) (k i)) ((a i).addr (x i))) := by
  have y := b.prom.speaker (v:=fun i => (a i).addr (x i)) (b.old.area.point m) h
  have r := b.old.survivors.read
    (x:=fun i : I => (a i).speaker (p i) ((a i).addr (x i)) (h i)) y
    (fun i => ((a i).speaker_ok _ _ (h i)).1) v l
  exact r.same fun i => congrArg _ ((a i).speaker_ok _ _ (h i)).2

theorem Refill.issue (b : G.Refill a u p t) (v : G.Idx k)
    (l : ∀ i, k i < (a i).len (u i)) :
    G.Issued (fun i => (a i).d) (fun i => (a i).warm (u i) (p i))
      (fun i => (a i).sourceAt (u i) (k i)) :=
  ⟨b.old.depot,b.prom.warm,fun ⦃_ _ _ x⦄ h m y => (b.pull h).shared (x:=x) m
    (fun j => (a _).available _ _ _ (y j)) (v.pull h) (fun _ => l _)⟩

structure Loaded (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U)
    (p : ∀ i, (a i).R → Prop) (t : I → Nat) : Prop where
  fill : G.Refill a u p t
  rep : G.Fast (fun i => (a i).plan (u i) (p i))

theorem Loaded.pull (b : G.Loaded a u p t) (h : Access G H f) :
    H.Loaded (fun j => a (f j)) (fun j => u (f j)) (fun j => p (f j)) (fun j => t (f j)) :=
  ⟨b.fill.pull h,b.rep.pull h⟩

theorem Loaded.warm (b : G.Loaded a u p t) (v : G.Idx k)
    (l : ∀ i, k i < (a i).len (u i))
    (r : G.Fast (fun i => (a i).d.farm (p i) ((a i).sourceAt (u i) (k i)))) :
    G.Paid (fun i => (a i).d.farm ((a i).warm (u i) (p i)) ((a i).sourceAt (u i) (k i)))
      (fun i => (a i).pace (u i) (p i) (t i)) :=
  ((b.fill.issue v l).add (p:=p) (q:=fun i => (a i).extraRows (u i) (p i))
    (fun i x => (a i).on _ _ x) (fun _ _ => Iff.rfl) b.rep.right.left r).le
      (fun _ => Shore.extra_le ..)

theorem Loaded.offer (b : G.Loaded a u p t) (v : G.Idx k)
    (l : ∀ i, k i < (a i).len (u i))
    (r : G.Fast (fun i => (a i).d.farm ((a i).warm (u i) (p i)) ((a i).sourceAt (u i) (k i)))) :
    G.Offers a u p (fun i => (a i).sourceAt (u i) (k i)) :=
  ⟨b.fill.strip,b.fill.guard.loc.sourceAt v l,fun i => (a i).source_mem _ _ (l i),
    (b.fill.issue v l).direct r,b.fill.guard.detours (p:=p) b.rep.left v l⟩

theorem Loaded.step (b : G.Loaded a u p t) (v : G.Idx k)
    (l : ∀ i, k i < (a i).len (u i)) :
    G.Paid (fun i => (a i).step (u i) (p i) (k i))
      (fun i => (a i).pace (u i) (p i) (t i)) := by
  apply ((b.fill.old.farm (Access.refl _) v l).le (fun _ => Shore.initial ..)).bind
  let K := G.extend (fun i => (a i).d.farm (p i) ((a i).sourceAt (u i) (k i)))
  have h : Access G K id := (Access.refl _).ext
  refine (K.here.right.paid _).pair ?_
  apply ((b.pull h).warm (v.pull h) l K.here.right).bind
  let U := K.extend (fun i => (a i).d.farm ((a i).warm (u i) (p i)) ((a i).sourceAt (u i) (k i)))
  have g : Access G U id := h.ext
  exact ((b.pull g).offer (v.pull g) l U.here.right).recover.le (fun _ => Shore.search_le ..)

theorem Loaded.steps (b : G.Loaded a u p t) :
    G.Paid (fun i => (a i).steps (u i) (p i))
      (fun i => (a i).bill (u i) (p i) (t i)) := by
  have h := atPlace_access G (fun i => (a i).len (u i))
  have m := b.fill.old.len
  exact (atPlace_work (f:=fun i => (a i).step (u i) (p i)) m
    (fun i _ => (a i).pace (u i) (p i) (t i))
    ((b.pull h).step (atPlace_idx m.2) (fun j => j.below))).le (fun _ => Shore.repeat_le ..)

end Planar.SCPU.Ctx
