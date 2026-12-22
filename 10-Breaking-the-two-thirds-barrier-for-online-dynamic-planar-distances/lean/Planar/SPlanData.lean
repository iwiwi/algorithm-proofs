module
public import Planar.SFrontier

@[expose] public section

namespace Planar.SCPU.Ctx
open QCircuit QCircuit.Layout QPiece Cell
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {u : I → CutPlan}
   {h m : I → Nat} {n : I → Nat} {a : ∀ i, ¬(u i).done}

theorem Idx.floor (p : G.Idx n) : G.Idx (fun i => floorSize (n i)) := by
  have t := (Idx.const G 100000).mul p.increment
  exact t.mul t

structure PlanData (G : Ctx I) (u : I → CutPlan) : Prop where
  board : G.Ribbon (fun i => (u i).b)
  phase : G.PhaseAt (fun i => (u i).k)
  d : G.Idx (fun i => (u i).d)
  t : G.Idx (fun i => (u i).t)

theorem PlanData.pull (p : G.PlanData u) (z : Access G H f) : H.PlanData (fun j => u (f j)) :=
  ⟨p.board.pull z,p.phase.pull z,p.d.pull z,p.t.pull z⟩

theorem PlanData.store (p : G.PlanData u) : G.Fast (fun i => (u i).input) :=
  p.board.store.pair ((show G.Idx (fun i => stage (u i).k) from p.phase).1.pair (p.d.1.pair p.t.1))

theorem PlanData.restore (w : G.Fast (fun i => (u i).input)) (v : G.Small h) (c : G.Count m)
    (s : ∀ i, (u i).b.Cap (h i) (m i))
    (d : G.Count (fun i => (u i).d)) (t : G.Count (fun i => (u i).t)) :
    G.PlanData u := by
  refine ⟨Ribbon.restore w.left v c s,⟨w.right.left,?_⟩,
    ⟨w.right.right.left,d⟩,⟨w.right.right.right,t⟩⟩
  exact (Count.const G 2).mono (by intro i;dsimp only;cases (u i).k <;> decide)

theorem PlanData.work (p : G.PlanData u) : G.Small (fun i => 2^(u i).rank) :=
  ((((p.board.few_h.add (Small.const G 1)).mul (Small.const G 512)).pow 128)).le
    (fun _ => CutPlan.limit _)

theorem PlanData.test (p : G.PlanData u) : G.Test (fun i => (u i).test) :=
  ((Check.le p.board.h (p.d.floor.mul (p.t.mul p.t))).and
    (Check.le p.board.marks (p.d.floor.mul p.t))).neg.bool.same
      (by intro i; apply Bool.eq_iff_iff.mpr;simp [CutPlan.test,CutPlan.done,fits,area,perimeter])

theorem PlanData.split (p : G.PlanData u) (a : ∀ i, ¬(u i).done) :
    G.Inspect (fun i => (u i).b.tiles) (fun i => ((u i).step (a i)).P) :=
  p.board.split (fun i => volume_large (u i).pos (a i)) p.phase

theorem PlanData.child (p : G.PlanData u) (a : ∀ i, ¬(u i).done) (j : Bool) :
    G.PlanData (fun i => (u i).child (a i) j) :=
  ⟨p.board.child (k:=fun i => (u i).k) (s:=fun i => (u i).step (a i)) (p.split a) j,
    p.phase.advance,p.d,p.t⟩

theorem PlanData.collected (p : G.PlanData u) (w : G.Fast (fun i => (u i).make.store)) :
    G.Collected (b:=fun i => (u i).b) (fun i => (u i).make) :=
  Collected.restore w p.work (fun _ => (CutPlan.valid _).size)
    (fun _ => (CutPlan.valid _).keys)

theorem PlanData.assemble (p : G.PlanData u) (a : ∀ i, ¬(u i).done)
    (l : G.Fast (fun i => ((u i).child (a i) false).make.store))
    (r : G.Fast (fun i => ((u i).child (a i) true).make.store)) :
    G.Fast (fun i => (u i).make.store) := by
  have y := Collected.merge (k:=fun i => (u i).k) (s:=fun i => (u i).step (a i))
    (l:=fun i => ((u i).child (a i) false).make) (r:=fun i => ((u i).child (a i) true).make)
    p.board (p.split a) ((p.child a false).collected l) ((p.child a true).collected r)
  exact (y.store p.board).same (by intro i;rw [(u i).more (a i)])

end Planar.SCPU.Ctx
