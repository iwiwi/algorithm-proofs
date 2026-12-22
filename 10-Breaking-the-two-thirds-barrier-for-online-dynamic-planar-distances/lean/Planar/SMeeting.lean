module
public import Planar.SMeetLeaf

@[expose] public section

namespace Planar.SCPU.Ctx
open QPiece Cell
variable {I : Type} {G : Ctx I} {W k : Nat} {s : I → Site}
   {w : ∀ i, (s i).Weight} {z : I → Nat}

theorem Rooted.meets {a : ∀ i, Ladder W (s i) k} (u : G.Rooted a z)
    (d : G.UnitSize z) (p : ∀ i, (s i).legal (w i))
    (r : G.Fast (fun i => (a i).store (w i))) :
    G.Meets (fun i => (s i).pane (w i)) (fun i => z i^(k+1)) := by
  induction k generalizing I with
  | zero =>
    have v := u.scene.tariffs p (r.same (fun i => (a i).start _))
    exact Meets.base (W:=W) ((u.scene.leaf v).meets u.2)
  | succ k ih =>
    have m := r.same (fun i => (a i).step (w i))
    have x : G.Contents (s:=s) (fun i => (a i).branch) (fun i => (a i).kids) w := m.right
    have b := u.link d p x
    refine Meets.base (W:=W) (b.family.meets b.each ?_ (u.branch.cost d) (d.count.pow _))
    intro J H f j l n
    have q := ih (s:=fun i : J => (a (f i)).branch.sub W (j i))
      (u.child (j:=j) l n) (d.pull l)
      (w:=fun i : J => (a (f i)).branch.price (w (f i)) (j i))
      (fun i : J => (a (f i)).branch.legal W (p (f i)) (j i)) ((x.pull l).read (j:=j) n)
    exact q.weaken (Bound.le _ (fun i => d.le _ _ (by omega) (f i)))

variable {a : ∀ i, Ladder W (s i) (k+1)} {x y : ∀ i, (s i).p.V}

theorem Base.cost (b : G.Base a z w) :
    G.Bound (fun i => (a i).branch.C.len+(a i).branch.C.dimension) (fun i => z i^(k+2)) :=
  b.rooted.branch.cost b.unit

theorem Base.meets (b : G.Base a z w) :
    G.Meets (fun i => (s i).large W (w i)) (fun i => z i^(k+2)) := by
  have x : G.Contents (s:=s) (fun i => (a i).branch) (fun i => (a i).kids) w := b.state.right
  refine b.assembly.family.meets b.assembly.each ?_ b.cost (b.unit.count.pow _)
  intro J H f j l n
  have q := (b.rooted.child (j:=j) l n).meets (s:=fun i : J => (a (f i)).branch.sub W (j i))
    (b.unit.pull l) (w:=fun i : J => (a (f i)).branch.price (w (f i)) (j i))
    (fun i : J => (a (f i)).branch.legal W (b.legal (f i)) (j i)) ((x.pull l).read (j:=j) n)
  exact q.weaken (Bound.le _ (fun i => b.unit.le _ _ (by omega) (f i)))

theorem Base.ask (b : G.Base a z w) (m : G.Idx (fun i => (s i).a.v (x i)))
    (n : G.Idx (fun i => (s i).a.v (y i))) :
    G.Paid (fun i => nat (((s i).large W (w i)).cost (x i) (y i))) (fun i => z i^(k+2)) :=
  b.assembly.ask (x:=x) (y:=y) b.cost (b.unit.count.pow _) m n

theorem Base.expose (b : G.Base a z w) :
    G.Expose (fun i => (s i).pane (w i)) (fun i => z i^(k+2)) :=
  b.assembly.expose b.cost (b.unit.count.pow _)

end Planar.SCPU.Ctx
