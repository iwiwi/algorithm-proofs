module
public import Planar.SBooks

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QFast
open SCPU.Sheet (record tag)
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {A : I → Type} {e : (i : I) → A i → Nat} {b : (i : I) → Book (A i)}
    {x : I → Hub} {W j a : I → Nat} {k : I → Key}

theorem Pages.put (u : G.Pages e b x W) (y : G.Idx (fun i => (k i).1))
    (z : G.Idx (fun i => (k i).2)) (v : G.Idx a)
    (h : ∀ i, (b i).has (k i)) (g : ∀ i, Book.seen (x i) (k i) = none)
    (p : ∀ i, a i ≤ W i) :
    G.Pages e b (fun i => (b i).putState (x i) (k i) (a i)) W := by
  have q := u.page y (fun i => (h i).1)
  have w := q.put z v (fun i => (h i).2)
  refine ⟨u.info,u.scale,?_,fun i => (u.lim i).put (u.info.valid i).choose_spec (h i) (g i) (p i)⟩
  apply Fast.same (u.rep.put y w)
  intro i
  unfold Bank.store
  rw [←Trie.write (fun j => record ((b i).get j) ((x i).state j))
    (fun j => record ((b i).get j) (((b i).putState (x i) (k i) (a i)).state j)) (h i).1
      (by intro j _ ne;simp [Book.putState,ne])]
  simp [Book.putState]

theorem Pages.top (u : G.Pages e b x W) (v : G.Tr (fun i => (x i).root)) :
    G.PairId (fun i => tag (e i) ((b i).top (x i))) := by
  have q := v.pick (Idx.const _ 0)
  have y := u.source q.num
  refine ⟨(cond q.present y.rep G.null).same ?_,y.bound.mono ?_⟩
  · intro i
    simp only [Book.top]
    cases (x i).root.pick 0 <;> rfl
  · intro i
    simp only [Book.top]
    cases (x i).root.pick 0
    · exact Nat.zero_le _
    · exact Nat.le_refl _

structure Central (G : Ctx I) {A : I → Type} (e : (i : I) → A i → Nat)
    (b : (i : I) → Book (A i)) (x : I → Hub) (W : I → Nat) : Prop where
  info : G.Catalog e b
  scale : G.Count W
  rep : G.Fast (fun i => Bank.full (b i) (x i))
  lim : ∀ i, Bank.Good (b i) (x i) (W i)

theorem Central.pull (u : G.Central e b x W) (h : Access G H f) :
    H.Central (A:=fun j => A (f j)) (fun j => e (f j)) (fun j => b (f j))
      (fun j => x (f j)) (fun j => W (f j)) :=
  ⟨u.info.pull h,u.scale.pull h,u.rep.pull h,fun _ => u.lim _⟩

theorem Central.bank (u : G.Central e b x W) : G.Pages e b x W :=
  ⟨u.info,u.scale,u.rep.left,fun i => (u.lim i).width⟩

theorem Central.tree (u : G.Central e b x W) : G.Tr (fun i => (x i).root) :=
  ⟨u.rep.right,(u.info.count.2.log.add (Small.const _ 1)).le
    (fun i => (u.lim i).ok.main.tall (QMinimum.Heap.deep _)),
   ((Count.const _ 1).add u.info.count.2).mono (fun i => (u.lim i).tree)⟩

theorem Central.top (u : G.Central e b x W) :
    G.PairId (fun i => tag (e i) ((b i).top (x i))) := u.bank.top u.tree

theorem Central.step (u : G.Central e b x W) (y : G.Idx (fun i => (k i).1))
    (z : G.Idx (fun i => (k i).2)) (v : G.Idx a)
    (h : ∀ i, (b i).has (k i)) (g : ∀ i, Book.seen (x i) (k i) = none)
    (p : ∀ i, a i ≤ W i) :
    G.Central e b (fun i => (b i).step (x i) (k i) (a i)) W := by
  have w := u.bank.put y z v h g p
  have n := u.info.count
  have r := Tr.change w.grid (Idx.const _ 1) y (w.active (Access.refl _) y) u.tree
    n.log2.increment (n.2.log.add (Small.const G 1)) n
  refine ⟨u.info,u.scale,w.rep.pair r.rep,?_⟩
  exact fun i => (u.lim i).step (u.info.valid i).choose_spec (h i) (g i) (p i)

def build {V : Type} (b : Book V) := b.count+b.volume

theorem Catalog.empty (u : G.Catalog e b) :
    G.Paid (fun i => Bank.store (b i) (b i).emptyHub) (fun i => build (b i)) := by
  have w := u.get (atPlace_access ..) (atPlace_idx u.count.2) (fun j => j.below)
  exact atPlace_work (f:=fun i j => record ((b i).get j) ((b i).get j).init)
    u.count (fun i j => ((b i).get j).size) w.start

theorem Catalog.start (u : G.Catalog e b) :
    G.Paid (fun i => Bank.full (b i) (b i).initial) (fun i => build (b i)) := by
  apply u.empty.bind
  let H := G.extend (fun i => Bank.store (b i) (b i).emptyHub)
  have e₁ : Access G H id := (Access.refl G).ext
  have v : H.Pages e b (fun i => (b i).emptyHub) (fun _ => 0) :=
    ⟨u.pull e₁,Count.const _ 0,H.here.right,
      fun i => Bank.Slots.empty (u.valid i).choose_spec 0⟩
  have n := v.info.count
  have w := plant v.grid (Idx.const H 1) v.active n.log2.increment
    (n.2.log.add (Small.const H 1)) n
  exact (v.rep.paid _).pair (w.le (fun i => Nat.le_add_right ..))

end Planar.SCPU.Ctx
