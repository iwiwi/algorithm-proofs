module
public import Planar.SPosts

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell Credit
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {d : I → Deck}
  {X : ∀ i, List (d i).V} {t : I → Nat} {j : ∀ i, (d i).C.I} {y : ∀ i, (d i).V}

theorem Check.branch {p : I → Prop} {x : I → Cell}
    (a : G.Check p) (h : (G.on p).Paid (fun i => x i) (fun i => t i))
    (k : (G.on (fun i => ¬p i)).Paid (fun i => x i) (fun i => t i)) :
    G.Paid x t :=
  Ctx.branch a.bool (h.use (fun i : {i // decide (p i) = true} => ⟨i.val,of_decide_eq_true i.property⟩))
    (k.use (fun i : {i // decide (p i) = false} => ⟨i.val,of_decide_eq_false i.property⟩))

theorem Route.aisle (u : G.Route d X) (m : G.Idx (fun i => (d i).tag (j i))) :
    G.Paid (fun i => seq (d i).badge ((d i).aisle (X i) (j i)))
      (fun i => ((d i).aisle (X i) (j i)).length) := by
  have p := u.family.member (j:=j) (Access.refl _) m
  let k i := ((d i).a (j i)).v
  let L i := ((d i).a (j i)).marks ++ (d i).extras (X i) (j i)
  have r : G.Roster (A:=fun i => (d i).C.V (j i)) k (fun i => ((d i).a (j i)).marks) :=
    ⟨p.1.survey.name,p.2⟩
  apply ((r.join (u.extras (j:=j) m)).le
    (t:=fun i => ((d i).aisle (X i) (j i)).length) (by simp [Deck.aisle])).bind
  let A := G.extend (fun i => seq (fun x => nat (k i x)) (L i))
  have w : A.Roster (A:=fun i => (d i).C.V (j i)) k L := ⟨r.name,A.here.right⟩
  have c := w.items (fun i x => pair (nat ((d i).tag (j i))) (nat (k i x)))
    (((m.ext _).1.pull w.access).pair w.code.1)
  apply (c.le (t:=fun i => ((d i).aisle (X i) (j i)).length) (by simp [Deck.aisle,L])).same
  intro i
  simp only [Deck.aisle,seq_map,Deck.badge,Deck.markOf,Deck.link,L,k,(d i).names]

theorem Route.posts (u : G.Route d X)
    (h : G.Bound (fun i => (d i).C.len+(d i).C.dimension) t) :
    G.Paid (fun i => seq (d i).badge ((d i).posts (X i))) t := by
  have b := u.family.all
  have v := flatten b.list (fun i => (d i).badge) (fun i => (d i).aisle (X i))
    ((u.pull b.access).aisle (j:=Item.x) b.code)
  exact (v.product (u.few.add (Small.const G 1)) (fun i => (d i).bill (X i))).weaken h

theorem Route.postCost (u : G.Route d X)
    (h : G.Bound (fun i => (d i).C.len+(d i).C.dimension) t) :
    G.Bound (fun i => ((d i).posts (X i)).length) t :=
  (Bound.product (u.few.add (Small.const G 1)) (by
    intro i
    rw [Deck.posts,RTrace.flatten_len]
    exact Nat.le_trans (Nat.le_add_left _ _) ((d i).bill (X i)))).trans h

structure Posts (G : Ctx I) (d : I → Deck) (X : ∀ i, List (d i).V) : Prop where
  route : G.Route d X
  list : G.Fast (fun i => seq (d i).badge ((d i).posts (X i)))

noncomputable abbrev atPost (G : Ctx I) (d : I → Deck) (X : ∀ i, List (d i).V) :=
  G.atItem (fun i => (d i).posts (X i)) (fun i => (d i).badge)

theorem Posts.pull (u : G.Posts d X) (h : Access G H f) :
    H.Posts (fun j => d (f j)) (fun j => X (f j)) := ⟨u.route.pull h,u.list.pull h⟩
theorem Posts.access (_ : G.Posts d X) : Access G (G.atPost d X) Item.i := item_access ..
theorem Posts.tag (u : G.Posts d X) :
    (G.atPost d X).Idx (fun i => (d i.i).tag i.x.1) :=
  ⟨(G.atPost d X).here.right.left,(u.route.family.all.name.pull u.access).count _⟩
theorem Posts.id (u : G.Posts d X) :
    (G.atPost d X).Idx (fun i => (d i.i).b.a.v ((d i.i).markOf i.x)) :=
  ⟨(G.atPost d X).here.right.right,(u.route.family.code.pull u.access).count _⟩

theorem Posts.exposed (u : G.Posts d X) :
    G.Paid (fun i => seq (fun x => nat ((d i).b.a.v x)) ((d i).exposed (X i)))
      (fun i => ((d i).posts (X i)).length) :=
  (mapLinear u.list (fun i x => nat ((d i).b.a.v ((d i).markOf x))) u.id.1).same
    (by intro i;rw [Deck.exposed,seq_map])

theorem Posts.chart (u : G.Posts d X) (m : G.Idx (fun i => (d i).b.a.v (y i))) :
    G.Paid (fun i => (d i).chart (X i) (y i)) (fun i => ((d i).posts (X i)).length) := by
  let q i (x : (d i).Post) := (d i).markOf x = y i
  let v i (l : List (d i).Post) :=
    sparse (d i).tag (fun _ => nat 1) ((l.filter (fun x => decide (q i x))).map Sigma.fst)
  let L i := (d i).posts (X i)
  let k i := (d i).badge
  apply foldLinear u.list v G.null
  have h := G.tail_access L k v
  have s := G.tail_code L k v
  have r : (G.atPost d X).Check (fun j => q j.i j.x) :=
    (Check.eq u.id (m.pull u.access)).same (fun j => ⟨(d j.i).b.a.inj _ _,congrArg _⟩)
  refine ((r.pull h).cond (s.put (u.tag.pull h) (Idx.const _ 1).1) s).same ?_
  intro i
  dsimp only [v,id]
  by_cases l : q i.i i.x <;> simp [l,sparse]

theorem visited (a : G.Fast (fun i => (d i).chart (X i) (y i)))
    (m : G.Idx (fun i => (d i).tag (j i))) :
    G.Check (fun i => j i ∈ (d i).visitors (X i) (y i)) :=
  (a.get m).empty.neg.check (fun i => (d i).visit_test ..)

end Planar.SCPU.Ctx
