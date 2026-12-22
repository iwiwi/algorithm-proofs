module
public import Planar.SPartition

@[expose] public section

namespace Planar.SCPU.Ctx
open QCircuit QCircuit.Layout QPiece Cell
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {b : I → Board} {w : ∀ i, Batch (b i)}
    {m n : I → Nat} {k : I → Phase}
    {s : ∀ i, (b i).p.Split (k i)}
    {l : ∀ i, Batch ((b i).sub ((s i).bond false))}
    {r : ∀ i, Batch ((b i).sub ((s i).bond true))}

structure Collected (G : Ctx I) {b : I → Board} (w : ∀ i, Batch (b i)) : Prop where
  ids : G.Enum (fun i => (w i).ids)
  storeAt : G.ReadAt (fun i => (w i).ids) (fun i x => ((w i).atLeaf x).store)
  who : G.ReadAt (fun i => (b i).d) (fun i e => nat ((w i).who e))

theorem Collected.pull (u : G.Collected w) (h : Access G H f) :
    H.Collected (b:=fun i => b (f i)) (fun i => w (f i)) :=
  ⟨u.ids.pull h,u.storeAt.pull h,u.who.pull h⟩

theorem Collected.store (u : G.Collected w) (a : G.Ribbon b) :
    G.Fast (fun i => (w i).store) :=
  u.ids.names.pair ((u.storeAt.tab u.ids).pair (u.who.tab a.net.d))

theorem Collected.restore (h : G.Fast (fun i => (w i).store)) (v : G.Small n)
    (size : ∀ i, (w i).C.len ≤ n i) (idx : ∀ i j, (w i).ids.key j < n i) :
    G.Collected w := by
  refine ⟨Enum.fromNames h.left v v.count ?_ (fun i j => Nat.le_of_lt (idx i j)),
    ReadAt.fromTab h.right.left,ReadAt.fromTab h.right.right⟩
  intro i;rw [(w i).ids.card (w i).C.idx];exact size i

theorem Collected.child (u : G.Collected w) (a : G.Ribbon b)
    {x : ∀ i, (w i).C.I} (j : G.Idx (fun i => (w i).ids.key (x i))) :
    G.Ribbon (fun i => (w i).atLeaf (x i)) := by
  obtain ⟨m,e,c⟩ := a.cap
  exact Ribbon.restore (u.storeAt.run j) a.few_h e (fun i => (w i).cap _ (c i))

theorem Collected.owner (u : G.Collected w) {e : ∀ i, (b i).p.D}
    (j : G.Idx (fun i => (b i).d.key (e i))) : G.Idx (fun i => (w i).who (e i)) :=
  ⟨u.who.run j,u.ids.codes.count (fun i => (w i).C.host (e i))⟩

theorem Collected.single (a : G.Ribbon b) :
    G.Collected (b:=b) (fun i => Batch.single (b i)) := by
  refine ⟨Enum.fin (Idx.const G 1) (Small.const G 1),?_,?_⟩
  · intro J H f i h _
    exact a.store.pull h
  · intro J H f e h _
    exact (Idx.const H 0).1

theorem Collected.merge (a : G.Ribbon b)
    (p : G.Inspect (fun i => (b i).tiles) (fun i => (s i).P))
    (u : G.Collected (b:=fun i => (b i).sub ((s i).bond false)) l)
    (v : G.Collected (b:=fun i => (b i).sub ((s i).bond true)) r) :
    G.Collected (b:=b) (fun i => Batch.join (s i) (l i) (r i)) := by
  refine ⟨u.ids.sum v.ids,?_,?_⟩
  · apply ReadAt.sum
    · exact u.storeAt
    · exact v.storeAt
  · intro J H f e h g
    let c j := (b (f j)).p.region.owns (s (f j)).P (e j)
    have test : H.Check c := a.owns p h g
    apply test.sides
    · let i := Subtype.val (p:=c)
      let d (j : Subtype c) : ((b (f (i j))).sub ((s (f (i j))).bond false)).p.D :=
        ⟨e (i j),Or.inl j.property⟩
      have t := (u.pull (h.comp (Access.use H i))).owner (e:=d) (g.use i)
      exact t.timesTwo.1.same (fun j => congrArg nat
        (Batch.left (s (f (i j))) (l _) (r _) _ j.property).symm)
    · let i := Subtype.val (p:=fun j => ¬c j)
      let d (j : {j // ¬c j}) : ((b (f (i j))).sub ((s (f (i j))).bond true)).p.D :=
        ⟨e (i j),Or.inl j.property⟩
      have t := (v.pull (h.comp (Access.use H i))).owner (e:=d) (g.use i)
      exact t.timesTwoPlus.1.same (fun j => congrArg nat
        (Batch.right (s (f (i j))) (l _) (r _) _ j.property).symm)

end Planar.SCPU.Ctx
