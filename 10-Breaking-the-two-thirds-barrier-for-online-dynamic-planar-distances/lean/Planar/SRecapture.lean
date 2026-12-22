module
public import Planar.SCold

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QPiece QSettle
open scoped Classical

namespace Shore
variable (a : Shore) (u : a.U) (p : a.R → Prop)
def strip := pair (a.relay p) (pair a.finder (pair (a.roster u p) (a.crops u p)))
def initCode (s : a.V) := Rect.seedCode a.d.b.a.v (fun v => some (a.seed u p s v))
end Shore

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Shore}
  {u : ∀ i, (a i).U} {p : ∀ i, (a i).R → Prop}
  {s v : ∀ i, (a i).V} {x : ∀ i, (a i).R}

theorem Guard.strip (b : G.Guard a u) (w : G.Checks a p) :
    G.Paid (fun i => (a i).strip (u i) (p i)) (fun i => (a i).z^9) := by
  apply ((b.area.relay w).pair b.area.finder).bind
  let K := G.extend (fun i => pair ((a i).relay (p i)) (a i).finder)
  have h : Access G K id := (Access.refl _).ext
  have z : K.Promotion a u p := ⟨b.pull h,w.pull h,K.here.right.left⟩
  exact (K.here.right.left.paid _).pair ((K.here.right.right.paid _).pair
    ((z.roster K.here.right.right).pair z.crops))

theorem Guard.promote (b : G.Guard a u) (w : G.Checks a p)
    (r : G.Fast (fun i => (a i).strip (u i) (p i))) : G.Strip a u p :=
  ⟨⟨⟨b,w,r.left⟩,r.right.left,r.right.right.left⟩,r.right.right.right⟩

abbrev Direct (G : Ctx I) (a : I → Shore) (p : ∀ i, (a i).R → Prop) (s : ∀ i, (a i).V) :=
  G.Values (A:=fun i => (a i).R) (fun i => (a i).d.rows)
    (fun i => (a i).d.direct (p i) (s i))

def Detours (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U) (p : ∀ i, (a i).R → Prop)
    (s : ∀ i, (a i).V) :=
  ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃v : ∀ j, (a (f j)).V⦄,
    Access G H f → H.Port (fun j => a (f j)) v →
    (∀ j, (a (f j)).unknown (u (f j)) (p (f j)) (v j)) →
    H.Idx (fun j => (a (f j)).detour (u (f j)) (s (f j)) (v j))

structure Offers (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U) (p : ∀ i, (a i).R → Prop)
    (s : ∀ i, (a i).V) : Prop where
  strip : G.Strip a u p
  name : G.Port a s
  here : ∀ i, s i ∈ (a i).points (u i)
  direct : G.Direct a (fun i => (a i).warm (u i) (p i)) s
  via : G.Detours a u p s

theorem Offers.pull (b : G.Offers a u p s) (h : Access G H f) :
    H.Offers (fun j => a (f j)) (fun j => u (f j)) (fun j => p (f j)) (fun j => s (f j)) :=
  ⟨b.strip.pull h,Idx.pull b.name h,fun _ => b.here _,b.direct.pull h,
    fun ⦃_ _ _ _⦄ k => b.via (h.comp k)⟩

theorem Offers.oneHop (b : G.Offers a u p s) (m : G.Port a v)
    (h : ∀ i, (a i).unknown (u i) (p i) (v i)) :
    G.Paid (fun i => nat ((a i).oneHop (u i) (p i) (s i) (v i)))
      (fun i => ((a i).groupAt (u i) (p i) (v i)).length) := by
  have r := b.strip.cluster.group m h
  exact r.low b.strip.area.atlas.ceiling
    (fun i => (a i).d.direct ((a i).warm (u i) (p i)) (s i)) (b.direct r.access r.code)

theorem Offers.seed (b : G.Offers a u p s) (m : G.Port a v)
    (h : ∀ i, (a i).unknown (u i) (p i) (v i)) :
    G.Paid (fun i => (a i).initCode (u i) (p i) (s i) (v i))
      (fun i => ((a i).groupAt (u i) (p i) (v i)).length) := by
  apply (b.oneHop m h).finish
  let K := G.extend (fun i => nat ((a i).oneHop (u i) (p i) (s i) (v i)))
  have q : Access G K id := (Access.refl _).ext
  have l : K.Idx (fun i => (a i).oneHop (u i) (p i) (s i) (v i)) :=
    ⟨K.here.right,(b.strip.area.atlas.ceiling.2.pull q).mono (fun _ => Minimum.capped ..)⟩
  have y := b.via (v:=v) q (Idx.pull m q) h
  have eq := Check.ident (fun i => (a i).d.b.a.inj) m b.name
  exact (Idx.pull m q).1.pair ((eq.pull q).choose (Idx.const _ 0) (l.min y)).1

theorem Offers.seeds (b : G.Offers a u p s) :
    G.Paid (fun i => seq ((a i).initCode (u i) (p i) (s i)) ((a i).outlets (u i) (p i)))
      (fun i => (a i).count (u i) (p i)) := by
  have l := b.strip.cluster.core
  have q := b.pull l.access
  have m := q.strip.area.point (x:=Item.x) l.code
  have y := q.seed m (fun j => ⟨_,rfl,((a j.i).base_iff ..).mp j.mem |>.2⟩)
  refine ((mapAll (A:=fun i => (a i).R) (L:=fun i => (a i).core (u i) (p i))
    (code:=fun i x => nat ((a i).d.rows.key x)) l.list
    (fun i x => (a i).initCode (u i) (p i) (s i) ((a i).addr x))
    (fun i x => ((a i).groupAt (u i) (p i) ((a i).addr x)).length) y).double ?_).same ?_
  · intro i;rw [Shore.counts];have := (a i).core_short (u i) (p i);omega
  · intro i;rw [Shore.outlets,seq_map]

theorem Offers.recover (b : G.Offers a u p s) :
    G.Paid (fun i => (a i).recovered (u i) (p i) (s i))
      (fun i => (a i).runSize (u i) (p i)) := by
  have r := b.strip.area.atlas
  have jobs := b.strip.aisle.job (fun i v c => (a i).seed (u i) (p i) (s i) v = c)
  let t i := (a i).runSize (u i) (p i)
  have job := jobs.weaken (s:=t) (Bound.le _ (fun i => Nat.le_of_eq ((a i).crop_size ..)))
  have y := b.strip.cluster.count
  have count : G.Bound (fun i => (a i).count (u i) (p i)) t :=
    Bound.le _ (fun _ => Nat.le_add_left ..)
  exact job.multiple (s:=s) (δ:=fun i => (a i).price (s i))
    (L:=fun i => (a i).outlets (u i) (p i))
    (r:=fun i v => some ((a i).seed (u i) (p i) (s i) v))
    (X:=fun i => (a i).vertices (u i) (p i)) (r.family.length.add y.2)
    b.name (fun i => SearchProof.single ((a i).starts _ _ _ (b.here i)))
    (fun i => (a i).d.b.p.G.vertices) (fun i => (a i).outlet_seeds _ _ _)
    (b.seeds.weaken count) (count.shrink (fun i => (a i).outlets_short ..))
    (fun i v _ => (a i).seed_bound _ _ _ v) r.ceiling.2
    (fun i v _ => (a i).ceiling v _) r.ceiling.2
    (fun i => (a i).d.b.p.G.vertices.distinct _) (fun i => (a i).d.b.p.G.vertices.mem _)
    (fun i => (a i).cap_vertices ..) y count

end Ctx
end Planar.SCPU
