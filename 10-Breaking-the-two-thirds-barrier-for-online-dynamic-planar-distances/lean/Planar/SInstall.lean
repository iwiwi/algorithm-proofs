module
public import Planar.SArchitecture

@[expose] public section

namespace Planar.SCPU.Ctx
open QCircuit QCircuit.Layout QPiece Cell
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {s : I → Drawing}
    {a : I → Settings} {W : Nat}

structure Parameters (G : Ctx I) (a : I → Settings) : Prop where
  d : G.Idx (fun i => (a i).d)
  z : G.Idx (fun i => (a i).z)

theorem Parameters.pull (u : G.Parameters a) (h : Access G H f) :
    H.Parameters (fun j => a (f j)) := ⟨u.d.pull h,u.z.pull h⟩

theorem Drawn.plan (u : G.Drawn s) (z : G.Parameters a) (k : Nat) :
    G.PlanData (fun i => (a i).plan (s i) k) :=
  ⟨u.ribbon,PhaseAt.const G .holes,z.d,z.z.pow k⟩

theorem Drawn.static (u : G.Drawn s) (z : G.Parameters a) (k : Nat)
    (w : 50 ≤ W) (h : ∀ i, (s i).b.p.holes ≤ 50) :
    G.Fast (fun i => (a i).static W (s i) k) := by
  induction k generalizing I with
  | zero => exact u.blueprint (fun i => Nat.le_trans (h i) w)
  | succ k ih =>
    let d i := (a i).batch (s i) k
    have e : G.Collected (b:=fun i => (s i).b) d := (u.plan z k).divide
    have t := e.ids.access
    have v := (u.pull t).child W (e.pull t) e.ids.idx
    refine (u.blueprint (fun i => Nat.le_trans (h i) w)).pair
      ((u.navigation e).pair (e.ids.tab
        (fun i j => (a i).static W ((a i).next W (s i) k j) k) ?_))
    exact ih v (z.pull t) (fun l => ((a l.i).proper (s l.i) k (h _) l.x).2)

theorem Capacities.names (u : G.Capacities s) (a : I → Settings) (k : Nat) :
    G.Count (fun i => ((a i).batch (s i) k).C.len) ∧
    G.Codes (fun i => ((a i).batch (s i) k).ids.key) := by
  have r := (((u.h.add (Count.const G 1)).mul (Count.const G 512)).pow 128)
  let x i := (a i).plan (s i) k
  exact ⟨r.mono (fun i => Nat.le_trans (x i).valid.size (x i).limit),
    ⟨_,r,fun i j => Nat.le_trans (Nat.le_of_lt ((x i).valid.keys j)) (x i).limit⟩⟩

theorem Capacities.built (u : G.Capacities s) (a : I → Settings) (k : Nat)
    (w : 50 ≤ W) (h : ∀ i, (s i).b.p.holes ≤ 50)
    (v : G.Fast (fun i => (a i).static W (s i) k)) :
    G.Built (s:=fun i => (s i).site) (fun i => (a i).stairs W (s i) k) := by
  induction k generalizing I with
  | zero => exact (u.scale (fun i => Nat.le_trans (h i) w)).scene v
  | succ k ih =>
    let d i := (a i).batch (s i) k
    have z : G.Fast (fun i => pair ((s i).site.blueprint W) (pair ((s i).navigation (d i))
        ((d i).ids.record (fun j => (a i).static W ((a i).next W (s i) k j) k)))) := v
    have r := (u.scale (fun i => Nat.le_trans (h i) w)).scene z.left
    have t := u.names a k
    have l := u.navigation (w:=d) t.1 t.2 z.right.left
    refine ⟨r,l,?_⟩
    intro J H f x q m
    have y : H.Fast (fun j => (a (f j)).static W ((a (f j)).next W (s (f j)) k (x j)) k) :=
      (z.right.right.pull q).digit (x:=x) m
    exact ih ((u.pull q).child (fun j => d (f j)) W x) (fun j => a (f j))
      (fun j => ((a (f j)).proper (s (f j)) k (h _) (x j)).2) y

theorem install (u : G.prepare.Drawn s) (z : G.prepare.Parameters a) (c : G.Capacities s)
    (k : Nat) (w : 50 ≤ W) (h : ∀ i, (s i).b.p.holes ≤ 50) :
    let data i := (a i).static W (s i) k
    G.Slow data ∧ (G.shift data).Built (s:=fun i => (s i).site) (fun i => (a i).stairs W (s i) k) := by
  intro data
  have t : (G.shift data).Capacities s := by
    obtain ⟨m,r,v⟩ := c.keys
    exact ⟨⟨m,r,v⟩,c.h,c.pad,c.cap,c.fee⟩
  exact ⟨slow_iff.mpr (u.static z k w h),t.built a k w h (G.shift data).here⟩

end Planar.SCPU.Ctx
