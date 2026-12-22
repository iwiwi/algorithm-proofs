module
public import Planar.SPatch

@[expose] public section

namespace Planar.SCPU
open Cell
open Planar.QMinimum (Tree Score Cache Heap)
universe u

def engine (x : Heap) :=
  pair (Tree.store x.rows) (pair (Tree.store x.cols) (Memo.store x.memo))

structure Fits (x : Heap) (N : Nat) : Prop where
  row : Tree.bound x.rows ≤ N
  col : Tree.bound x.cols ≤ N
  box : Memo.bound x.memo ≤ N

variable {N n m i : Nat} {x : Heap}

theorem Fits.empty (N : Nat) : Fits ⟨.void,.void,.clear⟩ N :=
  ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
theorem Fits.start (d : Score) (p : n ≤ N) (q : m ≤ N) : Fits (Heap.start d n m) N :=
  ⟨Nat.zero_le _,Nat.le_trans (Ctx.plant_limit _ _ _ _ _ _ (Nat.zero_le _)).2
    (Nat.max_le.mpr ⟨p,q⟩),Nat.zero_le _⟩

theorem Fits.insert (a : Fits x N) (d : Score) (v : Nat → Int) (q : m ≤ N) (b : i ≤ N) :
    Fits (Heap.insert d v n m i x) N := by
  let t := Tree.change (QMinimum.add d v) m i true (n.log2+1) 0 n x.rows
  have y : Tree.bound t ≤ N :=
    Nat.le_trans (Ctx.change_limit ..).2 (Nat.max_le.mpr ⟨q,Nat.max_le.mpr ⟨b,a.row⟩⟩)
  refine ⟨y,a.col,Nat.le_trans (Memo.patch_bound ..) ?_⟩
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨a.box,b⟩,Nat.max_le.mpr ⟨a.col,a.col⟩⟩

theorem Fits.erase (a : Fits x N) (d : Score) (v : Nat → Int) (q : n ≤ N) (b : i ≤ N) :
    Fits (Heap.erase d v n m i x) N := by
  let t := Tree.change (QMinimum.transpose d) n i false (m.log2+1) 0 m x.cols
  have y : Tree.bound t ≤ N :=
    Nat.le_trans (Ctx.change_limit ..).2 (Nat.max_le.mpr ⟨q,Nat.max_le.mpr ⟨b,a.col⟩⟩)
  refine ⟨a.row,y,Nat.le_trans (Memo.patch_bound ..) ?_⟩
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨a.box,Nat.zero_le _⟩,Nat.max_le.mpr ⟨a.col,y⟩⟩

namespace Ctx
variable {I J : Type u} {G : Ctx I} {H : Ctx J} {f : J → I}
    {d : I → Score} {v : I → Nat → Int} {x : I → Heap} {n m i : I → Nat}

structure Engine (G : Ctx I) (x : I → Heap) : Prop where
  row : G.Tr (fun i => (x i).rows)
  col : G.Tr (fun i => (x i).cols)
  box : G.Box (fun i => (x i).memo)

def Prices (G : Ctx I) (v : I → Nat → Int) :=
  ∀ ⦃J : Type u⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃j : J → Nat⦄,
    Access G H f → H.Idx j → H.Num (fun w => v (f w) (j w))

theorem Prices.pull (a : G.Prices v) (q : Access G H f) :
    H.Prices (fun j => v (f j)) :=
  fun ⦃_ _ _ _⦄ e k => a (q.comp e) k

theorem Grid.add (a : G.Grid d) (b : G.Prices v) : G.Grid (fun i => QMinimum.add (d i) (v i)) :=
  fun ⦃_ _ _ _ _⦄ e i j => (b e i).add (a e i j)

theorem Engine.pull (a : G.Engine x) (e : Access G H f) : H.Engine (fun j => x (f j)) :=
  ⟨a.row.pull e,a.col.pull e,a.box.pull e⟩

theorem Engine.rep (a : G.Engine x) : G.Fast (fun i => engine (x i)) :=
  a.row.rep.pair (a.col.rep.pair a.box.rep)
theorem Engine.top (a : G.Engine x) : G.PairId (fun i => (x i).top) := a.box.top

theorem Engine.insert (a : G.Engine x) (g : G.Grid d) (y : G.Prices v)
    (r : G.Idx n) (c : G.Idx m) (k : G.Idx i) :
    G.Engine (fun w => Heap.insert (d w) (v w) (n w) (m w) (i w) (x w)) := by
  have e : G.Grid (fun i => QMinimum.add (d i) (v i)) := g.add y
  have w := Tr.change e c k (Test.const G true) a.row r.log2.increment
    (r.2.log.add (Small.const G 1)) r
  exact ⟨w,a.col,Box.patch e (w.beginAt c k) (w.endAt c k) k.some c.log2.increment
    (c.2.log.add (Small.const G 1)) c a.col a.col a.box⟩

theorem Engine.erase (a : G.Engine x) (g : G.Grid d) (y : G.Prices v)
    (r : G.Idx n) (c : G.Idx m) (k : G.Idx i) :
    G.Engine (fun w => Heap.erase (d w) (v w) (n w) (m w) (i w) (x w)) := by
  have e : G.Grid (fun i => QMinimum.add (d i) (v i)) := g.add y
  have b : G.Grid (fun i => QMinimum.transpose (d i)) := g.transpose
  have z := c.2.log.add (Small.const G 1)
  have w := Tr.change b r k (Test.const G false) a.col c.log2.increment z c
  exact ⟨a.row,w,Box.patch e k k.increment (Opt.none G) c.log2.increment z c a.col w a.box⟩

theorem Engine.start (g : G.Grid d) (r : G.Idx n) (c : G.Idx m) :
    G.Paid (fun i => engine (Heap.start (d i) (n i) (m i))) m := by
  have b : G.Grid (fun i => QMinimum.transpose (d i)) := g.transpose
  have z : G.Probes (fun _ _ => true) := fun ⦃_ _ _ _⦄ _ _ => Test.const _ true
  have w := plant b r z c.log2.increment (c.2.log.add (Small.const G 1)) c
  exact (G.null.paid m).pair (w.pair (G.null.paid m))

end Ctx
end Planar.SCPU
