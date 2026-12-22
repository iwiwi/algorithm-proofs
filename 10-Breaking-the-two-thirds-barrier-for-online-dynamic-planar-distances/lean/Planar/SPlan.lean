module
public import Planar.SPowers

@[expose] public section

namespace Planar.SCPU
open Target Cell
variable {D E W : Nat}

noncomputable def Problem.plan (a : Problem D E) (W : Nat) :=
  pair (nat a.z) (pair a.lookup (a.mapData W))

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {a : I → Problem D E} {w : ∀ i, Weights (a i).m}

def Sized (G : Ctx I) (a : I → Problem D E) := G.Count (fun i => (a i).n)

theorem Sized.pull (y : G.Sized a) (h : Access G H f) : H.Sized (fun j => a (f j)) :=
  Count.pull (x:=fun i => (a i).n) y h

theorem Sized.total (y : G.Sized a) : G.Count (fun i => (a i).r) :=
  (((Count.const _ D).mul y).mono (fun i => (a i).sparse)).add (Count.mono y (fun i => (a i).few))

theorem Sized.h (y : G.Sized a) : G.Count (fun i => QRoot.H (a i).m (a i).k) :=
  (Count.const _ 54).mul y.total

theorem Sized.height (y : G.Sized a) : G.Small (fun i => (a i).d) :=
  (Small.const G 128).mul (y.h.log.add (Small.const _ 9))

theorem Sized.unit (y : G.Sized a) : G.UnitSize (fun i => (a i).z) :=
  ⟨fun i => (a i).zpos,Count.mono y (fun i => (a i).zle)⟩

theorem Sized.cap (y : G.Sized a) : G.Capacities (fun i => (a i).drawing) := by
  have t := Count.const G 4
  have u := Count.const G 1
  have b := (Count.const _ 2).mul y.h
  exact ⟨⟨_,t.mul (t.mul (t.mul (((Count.const _ 2).mul y.total).add u))),fun i => (a i).cap⟩,
    y.h,b.add u,y.h,((((y.h.add y).add u).mul (Count.pow y E)).add u)⟩

theorem Sized.len (y : G.Sized a) :
    G.Bound (fun i => (a i).branch.C.len) (fun i => (a i).z^7) :=
  Bound.product (y.height.floor.add (((Small.const _ 2).mul y.height).mul (Small.const _ (coeff D))))
    (fun i => Nat.le_trans (a i).count (Nat.mul_le_mul_left _ (Nat.le_succ _)))

theorem Sized.cost (y : G.Sized a) :
    G.Bound (fun i => (a i).branch.C.len+(a i).branch.C.dimension) (fun i => (a i).z^15) :=
  (y.len.more (fun i => Nat.pow_le_pow_right (a i).zpos (by decide : 7 ≤ 15))).add
    (Bound.product (Small.const G (2*coeff D))
      (fun i => Nat.le_trans (a i).dimension (Nat.mul_le_mul_left _ (Nat.le_succ _))))

theorem Given.parameters (g : G.Given a w) : G.Parameters (fun i => (a i).settings) :=
  ⟨(Idx.const G 128).mul (g.h.log2.add (Idx.const G 9)),
    (g.n.log2.div (Idx.const G 23)).twoPow (g.n.2.log.le (fun _ => Nat.div_le_self ..))⟩

theorem Given.plan (g : G.Given a w) (u : 50 ≤ W) : G.Fast (fun i => (a i).plan W) :=
  g.parameters.z.1.pair (g.lookup.pair (g.drawn.static g.parameters (8+1) u (fun i => (a i).width)))

structure Planned (G : Ctx I) (a : I → Problem D E) (W : Nat) : Prop where
  size : G.Sized a
  room : 50 ≤ W
  data : G.Fast (fun i => (a i).plan W)

theorem Planned.pull (u : G.Planned a W) (h : Access G H f) :
    H.Planned (fun j => a (f j)) W := ⟨u.size.pull h,u.room,u.data.pull h⟩

theorem Planned.built (u : G.Planned a W) :
    G.Built (s:=fun i => (a i).site) (fun i => (a i).top W) :=
  u.size.cap.built (fun i => (a i).settings) (8+1) u.room (fun i => (a i).width) u.data.right.right

theorem Planned.scene (u : G.Planned a W) : G.Scene (fun i => (a i).site) W := u.built.1
theorem Planned.links (u : G.Planned a W) :
    G.Links (s:=fun i => (a i).site) (fun i => (a i).branch) := u.built.2.1

theorem Planned.child (u : G.Planned a W) {j : ∀ l, (a (f l)).branch.C.I}
    (h : Access G H f) (m : H.Idx (fun l => (a (f l)).branch.tag (j l))) :
    H.Rooted (s:=fun l => (a (f l)).branch.sub W (j l))
      (fun l => ((a (f l)).top W).next (j l)) (fun l => (a (f l)).z) :=
  Built.rooted (u.built.2.2 (j:=j) h m) (u.size.height.pull h)
    (fun l => (a (f l)).proper W (j l))

theorem Planned.z (u : G.Planned a W) : G.Idx (fun i => (a i).z) :=
  ⟨u.data.left,u.size.unit.count⟩

theorem siteKey (a : Problem D E) : a.site.a.v = a.board.v.key := by
  change a.board.atlas.v = a.board.v.key
  rfl

theorem Planned.old (u : G.Planned a W) {x : ∀ i, Fin (a i).n} (m : G.Idx (fun i => (x i).val)) :
    G.Idx (fun i => (a i).site.a.v ((a i).old (x i))) := by
  have t : G.Fast (fun i => (Dict.fin (a i).n).record
    (fun x => nat ((a i).board.v.key ((a i).old x)))) := u.data.right.left.left
  have y : G.Fast (fun i => nat ((a i).board.v.key ((a i).old (x i)))) := t.digit (x:=x) m
  refine ⟨?_,u.scene.survey.name.count (fun i => (a i).old (x i))⟩
  exact y.same (fun i => congrArg nat (congrFun (siteKey (a i)).symm ((a i).old (x i))))

theorem Planned.wire (u : G.Planned a W) {e : ∀ i, Fin (a i).m} (m : G.Idx (fun i => (e i).val)) :
    G.Idx (fun i => (a i).site.dart ((a i).wire (e i))) := by
  have t : G.Fast (fun i => (Dict.fin (a i).m).record
    (fun e => nat ((a i).board.d.key ((a i).wire e)))) := u.data.right.left.right
  exact ⟨t.digit (x:=e) m,u.scene.darts.name.count (fun i => (a i).wire (e i))⟩

end Ctx
end Planar.SCPU
