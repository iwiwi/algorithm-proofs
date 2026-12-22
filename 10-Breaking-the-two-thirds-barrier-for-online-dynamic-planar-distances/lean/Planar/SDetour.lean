module
public import Planar.SScores

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Shore}
  {u : ∀ i, (a i).U} {p : ∀ i, (a i).R → Prop}
  {v : ∀ i, (a i).V} {x : ∀ i, (a i).R} {l : I → Nat}

abbrev Cached (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U) :=
  G.Fast (fun i => ((a i).profile (u i)).cache)

theorem Guard.cache (b : G.Guard a u) :
    G.Paid (fun i => ((a i).profile (u i)).cache) (fun i => (a i).z^10) :=
  b.profile.setup b.area.unit (k:=6) (Bound.le _ fun _ => Shore.width ..) (b.area.sites u)

theorem Guard.shiftTo (b : G.Guard a u) (c : G.Cached a u) (m : G.Port a v)
    (h : ∀ i, (a i).d.plain (v i)) :
    G.Shifted (fun i => (a i).profile (u i)) (fun i => (a i).shiftTo (u i) (v i)) :=
  ⟨⟨b.profile,c⟩,fun _ _ _ => Shore.ceiling ..,fun ⦃_ _ _ x⦄ k w n =>
    ((b.pull k).atSite (x:=x) n w).depart (y:=_) (fun _ => h _) (Idx.pull m k)⟩

theorem Cluster.outlets (b : G.Cluster a u p) :
    G.Paid (fun i => seq (fun x => nat ((a i).d.b.a.v x)) ((a i).outlets (u i) (p i)))
      (fun i => (a i).count (u i) (p i)) :=
  (b.core.map (B:=fun i => (a i).V) (fun i => (a i).d.b.a.v) (fun i => (a i).addr)
    ((b.area.pull b.core.access).point (x:=Item.x) b.core.code)).le
      (fun i => (a i).core_short ..)

theorem Cluster.routes (b : G.Cluster a u p) (c : G.Cached a u) :
    G.Paid (fun i => (a i).routes (u i) (p i))
      (fun i => ((a i).z^6+1)*(a i).count (u i) (p i)) := by
  apply (b.outlets.le (s:=_) (t:=fun i => ((a i).z^6+1)*(a i).count (u i) (p i))
    (fun i => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).bind
  let K := G.extend (fun i => seq (fun x => nat ((a i).d.b.a.v x)) ((a i).outlets (u i) (p i)))
  have h : Access G K id := (Access.refl _).ext
  have w : K.Names (fun i => (a i).d) (fun i => (a i).outlets (u i) (p i)) :=
    ⟨b.area.atlas.family.code,K.here.right⟩
  have k := h.comp w.access
  have r := b.prom.guard.pull k
  have cr := Fast.pull c k
  have g := r.shiftTo (v:=Item.x (A:=fun i => (a i).V) (L:=fun i => (a i).outlets (u i) (p i))) cr w.code
    (fun j => (a j.i).unnamed _ j.x _ (((a j.i).listed ..).mp j.mem))
  exact (w.repeat (t:=fun i => (a i).z^6) (fun i x => ((a i).profile (u i)).chart
    ((a i).shiftTo (u i) x)) (g.chart r.area.unit (r.area.sites _))).le
      (fun i => Nat.mul_le_mul_left _ ((a i).outlets_short ..))

theorem Cluster.chartData (b : G.Cluster a u p) :
    G.Paid (fun i => (a i).chartData (u i) (p i))
      (fun i => (a i).z^10 + ((a i).z^6+1)*(a i).count (u i) (p i)) := by
  apply (b.prom.guard.cache.le (fun i => Nat.le_add_right ..)).bind
  let K := G.extend (fun i => ((a i).profile (u i)).cache)
  have h : Access G K id := (Access.refl _).ext
  exact (K.here.right.paid _).pair (((b.pull h).routes K.here.right).le
    (fun i => Nat.le_add_left ..))

theorem Guard.detours (b : G.Guard a u)
    (q : G.Fast (fun i => (a i).chartData (u i) (p i)))
    (y : G.Idx l) (h : ∀ i, l i < (a i).len (u i)) :
    G.Detours a u p (fun i => (a i).sourceAt (u i) (l i)) := by
  intro J H f v r m w
  have g := (b.pull r).shiftTo (v:=v) (q.left.pull r) m
    (fun j => (a (f j)).unnamed _ _ _ (w j))
  have d := g.value (y.pull r) (fun _ => h _) (((q.right.pull r).get m).same
    (fun j => sparse.entry (a (f j)).d.b.a.inj (((a (f j)).listed ..).mpr (w j)) _))
  exact d.same fun j => (a (f j)).value_at _ _ _ (h _)

end Planar.SCPU.Ctx
