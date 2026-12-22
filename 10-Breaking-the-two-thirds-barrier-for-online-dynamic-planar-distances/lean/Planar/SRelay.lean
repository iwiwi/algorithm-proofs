module
public import Planar.SOutlet

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QPiece
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {A : I → Type} {d : ∀ i, Dict (A i)} {r : ∀ i, A i → Prop}
    {a : I → Shore} {p : ∀ i, (a i).R → Prop} {v : ∀ i, (a i).V}
    {u : ∀ i, (a i).U}

theorem Domain.select (t : G.Domain d) (w : G.Inspect d r) :
    G.Paid (fun i => seq (fun x => nat ((d i).key x)) ((d i).index.select (r i)))
      (fun i => (d i).size) :=
  (t.keep (fun i x => decide (r i x)) (w t.access t.code).bool).same
    (fun i => by rw [Index.select,Dict.order])

theorem Domain.count (t : G.Domain d) (c : G.Count (fun i => (d i).size)) (w : G.Inspect d r) :
    G.Paid (fun i => nat ((d i).index.count (r i))) (fun i => (d i).size) := by
  apply (t.select w).bind
  let L i := (d i).index.select (r i)
  let K := G.extend (fun i => seq (fun x => nat ((d i).key x)) (L i))
  have h : K.Roster (fun i => (d i).key) L := ⟨t.name,K.here.right⟩
  have small i : (L i).length ≤ (d i).size := by
    unfold L;rw [Index.len];exact Index.bound ..
  exact ((h.size (Count.mono (G:=K) c small)).le small).same (fun i => by unfold L;rw [Index.len])

theorem Coast.contact (b : G.Coast a) :
    G.Values (A:=fun i => (a i).R) (fun i => (a i).d.rows) (fun i => (a i).d.pointKey) :=
  fun ⦃_ _ _ _⦄ h m => (b.pull h).point m

theorem Coast.finder (b : G.Coast a) :
    G.Paid (fun i => (a i).finder) (fun i => (a i).z^9) := by
  apply ((b.rows.rows.collect b.contact).weaken b.count).bind
  let K := G.extend (fun i => (a i).d.rows.grouped (a i).d.pointKey)
  have h : Access G K id := (Access.refl _).ext
  have z := b.pull h
  exact (K.here.right.paid _).pair ((z.rows.rows.samples z.contact K.here.right).weaken z.count)

theorem Coast.relay (b : G.Coast a) (w : G.Checks a p) :
    G.Paid (fun i => (a i).relay (p i)) (fun i => (a i).z^9) := by
  apply ((b.rows.rows.select w).weaken b.count).bind
  let L i := (a i).ix.select (p i)
  let K := G.extend (fun i => seq (fun x => nat ((a i).d.rows.key x)) (L i))
  have h : Access G K id := (Access.refl _).ext
  have z : K.Roster (A:=fun i => (a i).R) (fun i => (a i).d.rows.key) L :=
    ⟨b.rows.rows.name,K.here.right⟩
  refine (buildGroups (L:=L) (code:=fun i x => nat ((a i).d.rows.key x))
    (f:=fun i => (a i).d.pointKey) z.list (b.contact (h.comp z.access) z.code)).weaken
    ((b.pull h).count.shrink ?_)
  intro i;unfold L;rw [Index.len];exact Index.bound ..

structure Promotion (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U)
    (p : ∀ i, (a i).R → Prop) : Prop where
  guard : G.Guard a u
  own : G.Checks a p
  data : G.Fast (fun i => (a i).relay (p i))

theorem Promotion.pull (b : G.Promotion a u p) (h : Access G H f) :
    H.Promotion (fun j => a (f j)) (fun j => u (f j)) (fun j => p (f j)) :=
  ⟨b.guard.pull h,b.own.pull h,b.data.pull h⟩

theorem Promotion.area (b : G.Promotion a u p) : G.Coast a := b.guard.area

theorem Promotion.shared (b : G.Promotion a u p) (m : G.Port a v) :
    G.Check (fun i => (a i).shared (p i) (v i)) :=
  (b.data.get m).empty.neg.check (fun i => (a i).relay_present ..)

theorem Promotion.speaker (b : G.Promotion a u p) (m : G.Port a v)
    (h : ∀ i, (a i).shared (p i) (v i)) :
    G.Slot a (fun i => (a i).speaker (p i) (v i) (h i)) :=
  ⟨(b.data.get m).left.same (fun i => (a i).speaker_key ..),b.area.rows.rows.name.count _⟩

theorem Promotion.warm (b : G.Promotion a u p) :
    G.Checks a (fun i => (a i).warm (u i) (p i)) := by
  intro J H f x h m
  have g := b.pull h
  exact (b.own h m).or ((g.shared (g.area.point (x:=x) m)).and (b.guard.covered h m).neg)

theorem Promotion.cold (b : G.Promotion a u p) :
    G.Checks a (fun i => (a i).cold (u i) (p i)) := by
  intro J H f x h m
  have g := b.pull h
  exact (g.shared (g.area.point (x:=x) m)).neg.and (b.guard.covered h m).neg

abbrev Found (G : Ctx I) (a : I → Shore) := G.Fast (fun i => (a i).finder)

theorem Promotion.roster (b : G.Promotion a u p) (l : G.Found a) :
    G.Paid (fun i => (a i).roster (u i) (p i)) (fun i => (a i).z^9) := by
  have r : G.Roster (A:=fun i => (a i).R) (fun i => (a i).d.rows.key)
      (fun i => (a i).d.eachVertex) := ⟨b.area.rows.rows.name,Fast.right l⟩
  refine ((b.area.rows.rows.count b.area.rows.size.2 b.cold).weaken b.area.count).pair ?_
  exact (r.keep _ (b.cold r.access r.code).bool).weaken
    (b.area.count.shrink (fun i => (a i).d.rows.samples_le _))

structure Cluster (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U)
    (p : ∀ i, (a i).R → Prop) : Prop where
  prom : G.Promotion a u p
  finder : G.Found a
  roster : G.Fast (fun i => (a i).roster (u i) (p i))

theorem Cluster.pull (b : G.Cluster a u p) (h : Access G H f) :
    H.Cluster (fun j => a (f j)) (fun j => u (f j)) (fun j => p (f j)) :=
  ⟨b.prom.pull h,Fast.pull (G:=G) (X:=fun i => (a i).finder) b.finder h,b.roster.pull h⟩

theorem Cluster.area (b : G.Cluster a u p) : G.Coast a := b.prom.area

theorem Cluster.core (b : G.Cluster a u p) :
    G.Roster (A:=fun i => (a i).R) (fun i => (a i).d.rows.key)
      (fun i => (a i).core (u i) (p i)) :=
  ⟨b.area.rows.rows.name,b.roster.right⟩

theorem Cluster.count (b : G.Cluster a u p) :
    G.Idx (fun i => (a i).count (u i) (p i)) :=
  ⟨b.roster.left,b.area.rows.size.2.mono (fun i => (a i).ix.bound _)⟩

theorem Cluster.group (b : G.Cluster a u p) (m : G.Port a v)
    (t : ∀ i, (a i).unknown (u i) (p i) (v i)) :
    G.Roster (A:=fun i => (a i).R) (fun i => (a i).d.rows.key)
      (fun i => (a i).groupAt (u i) (p i) (v i)) := by
  refine ⟨b.area.rows.rows.name,((Fast.left b.finder).get m).same ?_⟩
  intro i
  rw [←(a i).near_eq _ _ _ (t i)]
  exact Dict.retrieve ..

end Planar.SCPU.Ctx
