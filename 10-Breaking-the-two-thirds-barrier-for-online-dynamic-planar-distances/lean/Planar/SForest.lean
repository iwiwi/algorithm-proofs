module
public import Planar.SBreadth

@[expose] public section

namespace Planar.SCPU.Ctx
open QCircuit QCircuit.Layout
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {b : I → Net}
  {S : ∀ i, (b i).D → Prop} {u : ∀ i, (b i).Forest (S i)}
  {r x y : ∀ i, (b i).V} {e : ∀ i, (b i).D} {a : ∀ i, (b i).A.Tree}

structure TreeRead (G : Ctx I) (b : I → Net) (a : ∀ i, (b i).A.Tree) : Prop where
  net : G.Network b
  root : G.Idx (fun i => (b i).v.key (a i).root)
  atVertex : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x : ∀ j, (b (f j)).V⦄,
    Access G H f → H.Idx (fun j => (b (f j)).v.key (x j)) →
    H.Idx (fun j => (a (f j)).depth (x j)) ∧
    H.Idx (fun j => (b (f j)).d.key ((a (f j)).pick (x j)))

theorem Network.dist (w : G.Network b) (s : G.Inspect (fun i => (b i).d) S)
    (u : ∀ i, (b i).Forest (S i)) (m : G.Idx (fun i => (b i).v.key (r i)))
    (n : G.Idx (fun i => (b i).v.key (x i))) :
    G.Idx (fun i => (b i).dist (S i) (u i) (r i) (x i)) := by
  let c i := (b i).v.size
  have l := Enum.fin w.v.size w.v.few
  let t i : Fin (c i) := ⟨_,(b i).dist_lt (S i) (u i) (r i) (x i)⟩
  let p (i) (j : Fin (c i)) := (b i).dist (S i) (u i) (r i) (x i) = j.val
  apply l.one p t (fun _ => rfl) (fun _ _ h => Fin.ext h.symm)
  let M := G.each (fun i => Dict.fin (c i))
  have h := l.access
  have adj := (w.edge s).pull h
  have small : M.Small (fun j => j.x.val) :=
    (w.v.few.pull h).le (fun j => Nat.le_of_lt j.x.isLt)
  have j : M.Idx (fun j => j.x.val) := l.idx
  have hit {k} := adj.wave (k:=k) (w.v.pull h) (m.pull h) (n.pull h)
  exact ((hit j small).and ((Check.eq j (Idx.const M 0)).or
    (hit (j.sub (Idx.const M 1)) (small.le (fun _ => Nat.sub_le ..))).neg)).same
    (fun z => ((b z.i).exact_level (S z.i) (u z.i) (r z.i) z.x.val (x z.i)).symm)

theorem Network.parent (w : G.Network b) (s : G.Inspect (fun i => (b i).d) S)
    (u : ∀ i, (b i).Forest (S i)) (m : G.Idx (fun i => (b i).v.key (r i)))
    (n : G.Idx (fun i => (b i).v.key (x i))) :
    G.Idx (fun i => (b i).d.key ((b i).parentDart (S i) (u i) (r i) (x i))) := by
  apply w.d.find (fun i => (b i).Candidate (S i) (u i) (r i) (x i)) (fun i => (b i).possible ..)
  have h := w.d.access
  have z := w.pull h
  have e := w.d.idx
  have q := n.pull h
  have a := z.dist (s.pull h) (fun j => u j.i) (m.pull h) (z.dest e)
  exact (z.v.eq (z.vertex e) q).and (((w.v.eq n m).neg.pull h).imp
    ((s h e).and (Check.eq ((w.dist s u m n).pull h) a.increment)))

theorem Network.breadth (w : G.Network b) (s : G.Inspect (fun i => (b i).d) S)
    (u : ∀ i, (b i).Forest (S i)) (m : G.Idx (fun i => (b i).v.key (r i))) :
    G.TreeRead b (fun i => (b i).breadth (S i) (u i) (r i)) := by
  refine ⟨w,m,?_⟩
  intro J H f x h n
  exact ⟨(w.pull h).dist (s.pull h) (fun j => u (f j)) (m.pull h) n,
    (w.pull h).parent (s.pull h) (fun j => u (f j)) (m.pull h) n⟩

theorem TreeRead.pull (z : G.TreeRead b a) (h : Access G H f) :
    H.TreeRead (fun j => b (f j)) (fun j => a (f j)) :=
  ⟨z.net.pull h,z.root.pull h,fun ⦃_ _ _ _⦄ v => z.atVertex (h.comp v)⟩

theorem TreeRead.depth (z : G.TreeRead b a) (k : G.Idx (fun i => (b i).v.key (x i))) :
    G.Idx (fun i => (a i).depth (x i)) := (z.atVertex (Access.refl _) k).1

theorem TreeRead.pick (z : G.TreeRead b a) (k : G.Idx (fun i => (b i).v.key (x i))) :
    G.Idx (fun i => (b i).d.key ((a i).pick (x i))) := (z.atVertex (Access.refl _) k).2

theorem TreeRead.up (z : G.TreeRead b a) (m : G.Idx (fun i => (b i).d.key (e i))) :
    G.Check (fun i => (a i).Up (e i)) :=
  (z.net.v.eq (z.net.vertex m) z.root).neg.and (z.net.d.eq (z.pick (z.net.vertex m)) m)

theorem TreeRead.outside (z : G.TreeRead b a) :
    G.Inspect (fun i => (b i).d) (fun i => (a i).outside) :=
  fun ⦃_ _ _ _⦄ h m =>
    (((z.pull h).up m).or ((z.pull h).up ((z.net.pull h).rev m))).neg

theorem TreeRead.under (z : G.TreeRead b a)
    (m : G.Idx (fun i => (b i).v.key (x i))) (n : G.Idx (fun i => (b i).v.key (y i))) :
    G.Check (fun i => (a i).Under (x i) (y i)) := by
  have adj : G.Adj (fun i => (b i).v) (fun i => (b i).branchStep (a i)) := by
    intro J H f x y h g k
    have w := z.net.pull h
    exact (w.v.eq k (z.root.pull h)).neg.and (w.v.eq (w.dest ((z.pull h).pick k)) g)
  exact (adj.reach z.net.v m n).same (fun _ => Net.branch_reach)

theorem Network.tree (w : G.Network b) (m : G.Idx (fun i => (b i).v.key (r i))) :
    G.TreeRead b (fun i => (b i).breadth (fun _ => True) (b i).everything (r i)) :=
  w.breadth (Inspect.top ..) (fun _ => Net.everything _) m

theorem TreeRead.dual (z : G.TreeRead b a) {t : ∀ i, (b i).F}
    (m : G.Idx (fun i => (b i).f.key (t i))) :
    G.TreeRead (fun i => (b i).dual)
      (fun i => (b i).dual.breadth (a i).outside ((b i).cotree (a i)) (t i)) :=
  z.net.dual.breadth z.outside (fun _ => Net.cotree ..) m

end Planar.SCPU.Ctx
