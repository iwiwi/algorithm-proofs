module
public import Planar.SBeam

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QCircuit QCircuit.Layout QPiece RTrace

variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {d : I → Deck}
  {X : ∀ i, List (d i).V} {a b v y : ∀ i, (d i).V} {t : I → Nat}
  {s : ∀ i, (d i).Post}

theorem ReadyAt.incoming (u : G.ReadyAt d X t)
    (z : G.Fast (fun i => (d i).forward ((d i).want (X i)) (a i)))
    (r : G.Fast (fun i => (d i).chart (X i) (y i)))
    (n : Shown d X y) (m : G.Named d y) (l : ∀ i, s i ∈ (d i).posts (X i))
    (k : G.Idx (fun i => (d i).tag (s i).1))
    (w : G.Named d (fun i => (d i).markOf (s i))) :
    G.Check (fun i => (d i).incoming (X i) (a i) (y i) (s i)) := by
  let q i := (s i).1 ∈ (d i).visitors (X i) (y i)
  have g : G.Check q := visited (j:=fun i => (s i).1) (d:=d) (X:=X) (y:=y) r k
  have p := u.route.family
  have left := p.fromAt z n m
  have right := p.fromAt (y:=fun i => (d i).markOf (s i)) z
    (fun i => (d i).visible (X i) (s i) (l i)) w
  have ne := ((Check.eq w m).same (q:=fun i => (d i).markOf (s i) = y i)
    (fun i => ⟨(d i).b.a.inj _ _,congrArg _⟩)).neg
  apply g.split
  · have h := Access.use G (Subtype.val : Subtype q → I)
    have e := (u.ready.aisle.pull h).price (j:=fun i : Subtype q => (s i.val).1)
      (x:=fun i : Subtype q => (d i.val).markOf (s i.val)) (y:=fun i : Subtype q => y i.val)
      (fun i : Subtype q => (d i.val).shows_at (X i.val) (l i.val) i.property)
      (k.pull h) (Idx.pull w h) (Idx.pull m h)
    exact (g.pull h).and ((ne.pull h).and (Check.eq (left.pull h) ((right.pull h).add e)))
  · exact (Check.const _ False).same (fun j => ⟨False.elim,fun h => j.property h.1⟩)

noncomputable abbrev Incoming (d : I → Deck) (X : ∀ i, List (d i).V) :=
  ∀ i, (d i).C.Arc ((d i).want (X i))

theorem Posts.inbound (u : G.Posts d X) (w : G.ReadyAt d X t)
    (z : G.Fast (fun i => (d i).forward ((d i).want (X i)) (a i)))
    (n : Shown d X y) (m : G.Named d y)
    (p : Shown d X a) (neq : ∀ i, a i ≠ y i) :
    ∃ e : Incoming d X, (∀ i, (d i).arm (X i) (a i) (y i) (e i)) ∧
      G.Paid (fun i => (d i).badge ((d i).post (X i) (e i))) t := by
  let h i := (d i).findable (X i) (a i) (y i) (p i) (n i) (neq i)
  let ok i := (d i).incoming (X i) (a i) (y i)
  let q i := Choice.first (ok i) (h i)
  have e (i) := (d i).restore (X i) (a i) (y i) (q i) (Choice.selected _ (h i)).1
    (Choice.selected _ (h i)).2
  refine ⟨fun i => (e i).choose,fun i => (e i).choose_spec.1,?_⟩
  have bound := u.route.postCost w.cost
  apply ((u.chart (y:=y) m).weaken bound).bind
  let K := G.extend (fun i => (d i).chart (X i) (y i))
  have l : Access G K _root_.id := (Access.refl G).ext
  have r := u.pull l
  have b := l.comp r.access
  let U := Item (fun i => (d i).posts (X i))
  have goal := (w.pull b).incoming (s:=fun j : U => j.x) (a:=fun j : U => a j.i)
    (y:=fun j : U => y j.i) (z.pull b) (K.here.right.pull r.access)
    (fun j => n j.i) (Idx.pull m b) (fun j => j.mem) r.tag r.id
  exact ((select r.list ok h goal).weaken bound).same
    (fun i => congrArg (d i).badge (e i).choose_spec.2.symm)

variable {e r : Incoming d X}
structure InHand (G : Ctx I) (d : I → Deck) (X : ∀ i, List (d i).V)
    (a y : ∀ i, (d i).V) (e : Incoming d X) : Prop where
  fit : ∀ i, (d i).arm (X i) (a i) (y i) (e i)
  tag : G.Idx (fun i => (d i).tag (e i).i)
  key : G.Idx (fun i => ((d i).a (e i).i).v (e i).x)

theorem InHand.pull (u : G.InHand d X a y e) (h : Access G H f) :
    H.InHand (fun j => d (f j)) (fun j => X (f j)) (fun j => a (f j))
      (fun j => y (f j)) (fun j => e (f j)) :=
  ⟨fun _ => u.fit _,u.tag.pull h,u.key.pull h⟩

theorem Family.hand (u : G.Family d)
    (p : ∀ i, (d i).arm (X i) (a i) (y i) (e i))
    (l : G.Fast (fun i => (d i).badge ((d i).post (X i) (e i)))) :
    G.InHand d X a y e := by
  have v : G.Named d (fun i => (d i).markOf ((d i).post (X i) (e i))) := ⟨l.right,u.code.count _⟩
  exact ⟨p,⟨l.left,u.all.name.count _⟩,Idx.same v (fun i => ((d i).names _ _).symm)⟩

theorem InHand.tip (u : G.InHand d X a y e) (l : G.Named d y) :
    G.Idx (fun i => ((d i).a (e i).i).v (e i).y) :=
  Idx.same l (fun i => (congrArg (d i).b.a.v (u.fit i).tip.symm).trans ((d i).names _ _).symm)

theorem InHand.transport (u : G.InHand d X b y r) (k : ∀ i, (e i).i = (r i).i) :
    G.Idx (fun i => ((d i).a (e i).i).v ((k i).symm ▸ (r i).x)) := by
  apply u.key.same
  intro i
  have aux (j l : (d i).C.I) (k : j = l) (x : (d i).C.V l) :
      ((d i).a l).v x = ((d i).a j).v (k.symm ▸ x) := by cases k;rfl
  exact aux _ _ (k i) (r i).x

end Planar.SCPU.Ctx
