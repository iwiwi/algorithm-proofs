module
public import Planar.SFringe

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QPiece
variable {I : Type} {G : Ctx I} {k t : I → Nat} {d : I → Deck}
    {S : ∀ i, (d i).V → Prop}
    {c : ∀ i, Crop (d i) (S i) ((d i).C.visible (S i))}
    {L X Y : ∀ i, List (d i).V} {s : ∀ i, (d i).V}

abbrev Names (G : Ctx I) (d : I → Deck) (X : ∀ i, List (d i).V) :=
  G.Roster (A:=fun i => (d i).V) (fun i => (d i).b.a.v) X

theorem Whole.row (p : G.Whole c k t) (u : ∀ i, (d i).C.visible (S i) (s i))
    (a : G.Idx (fun i => (d i).b.a.v (s i)))
    (y : G.Names d Y) (m : ∀ i v, v ∈ Y i → (d i).C.visible (S i) v)
    (e : G.Bound (fun i => (Y i).length) t) :
    G.Paid (fun i => (d i).b.row (Y i) (s i)) t := by
  apply (p.forward (s:=s) u a).bind
  let H := G.extend (fun i => (d i).forward (S i) (s i))
  have l := y.pull (show Access G H id from (Access.refl G).ext)
  apply Paid.weaken (G:=H) _ e
  apply l.tabulate (fun i v => nat ((d i).b.cost (s i) v))
  exact ((H.here.right.pull l.access).get l.code).same
    (fun i => (d _).from_entry _ _ (m _ _ i.mem))

theorem Whole.col (p : G.Whole c k t) (u : ∀ i, (d i).C.visible (S i) (s i))
    (a : G.Idx (fun i => (d i).b.a.v (s i)))
    (y : G.Names d Y) (m : ∀ i v, v ∈ Y i → (d i).C.visible (S i) v)
    (e : G.Bound (fun i => (Y i).length) t) :
    G.Paid (fun i => (d i).b.col (Y i) (s i)) t := by
  apply (p.reverse (s:=s) u a).bind
  let H := G.extend (fun i => (d i).reverse (S i) (s i))
  have l := y.pull (show Access G H id from (Access.refl G).ext)
  apply Paid.weaken (G:=H) _ e
  apply l.tabulate (fun i v => nat ((d i).b.cost v (s i)))
  exact ((H.here.right.pull l.access).get l.code).same
    (fun i => (d _).to_entry _ _ (m _ _ i.mem))

theorem Whole.matrix (p : G.Whole c k t)
    (x : G.Names d X) (h : ∀ i v, v ∈ X i → (d i).C.visible (S i) v)
    (y : G.Names d Y) (m : ∀ i v, v ∈ Y i → (d i).C.visible (S i) v)
    (e : G.Bound (fun i => (Y i).length) t) :
    G.Paid (fun i => (d i).b.matrix (X i) (Y i)) (fun i => (t i+1)*(X i).length) := by
  apply x.repeat (t:=t) (fun i => (d i).b.row (Y i))
  exact (p.pull x.access).row (s:=fun i : Item (A:=fun q => (d q).V) X => i.x) (Y:=fun i : Item (A:=fun q => (d q).V) X => Y i.i)
    (fun i : Item (A:=fun q => (d q).V) X => h _ _ i.mem) x.code (y.pull x.access) (fun _ => m _) (e.pull x.access)

theorem Whole.marks (p : G.Whole c k t) :
    G.Bound (fun i => (d i).b.a.marks.length) t := by
  apply p.limit.shrink
  intro i
  apply Nat.le_trans _ (p.cap i)
  rw [Deck.namesAt,(d i).b.p.G.vertices.len,←(d i).b.p.G.vertices.count_list
    (d i).b.a.unique (d i).b.a.active]
  exact (d i).b.p.G.vertices.count_le (fun _ => (d i).C.inherited _)

theorem Whole.fullTable (p : G.Whole c k t)
    (x : G.Names d (fun i => (d i).b.a.marks)) :
    G.Paid (fun i => (d i).b.fullTable) (fun i => (t i+1)*(d i).b.a.marks.length) := by
  have h : ∀ i v, v ∈ (d i).b.a.marks → (d i).C.visible (S i) v :=
    fun i v u => (d i).C.inherited _ (((d i).b.a.active _).mp u)
  exact p.matrix (X:=fun i => (d i).b.a.marks) (Y:=fun i => (d i).b.a.marks)
    x h x h p.marks

theorem Whole.fringe (p : G.Whole c k t)
    (x : G.Names d X) (r : G.Small (fun i => (X i).length))
    (h : ∀ i v, v ∈ X i → (d i).C.visible (S i) v)
    (m : G.Names d (fun i => (d i).b.a.marks)) :
    G.Paid (fun i => (d i).b.fringe (X i)) t := by
  let Y := fun i => (d i).b.a.marks ++ X i
  have e : G.Bound (fun i => (Y i).length) t :=
    (p.marks.add (Bound.constant r)).shrink (by simp [Y])
  have v : ∀ i w, w ∈ Y i → (d i).C.visible (S i) w := fun i w u =>
    (List.mem_append.mp u).elim (fun z => (d i).C.inherited _ (((d i).b.a.active _).mp z))
      (h i w)
  apply ((m.join x).weaken p.marks).bind
  let H := G.extend (fun i => seq (fun x => nat ((d i).b.a.v x)) (Y i))
  have a : Access G H id := (Access.refl G).ext
  have l := x.pull a
  have y : H.Names d Y := ⟨x.name,H.here.right⟩
  have f := a.comp l.access
  apply l.few (t:=t) (fun i => (d i).b.bundle (X i)) _ r
  exact ((p.pull f).row (s:=fun i : Item (A:=fun q => (d q).V) X => i.x) (Y:=fun i : Item (A:=fun q => (d q).V) X => Y i.i) (fun i : Item (A:=fun q => (d q).V) X => h _ _ i.mem)
    l.code (y.pull l.access) (fun _ => v _) (e.pull f)).pair
    ((p.pull f).col (s:=fun i : Item (A:=fun q => (d q).V) X => i.x) (Y:=fun i : Item (A:=fun q => (d q).V) X => Y i.i) (fun i : Item (A:=fun q => (d q).V) X => h _ _ i.mem)
      l.code (y.pull l.access) (fun _ => v _) (e.pull f))

end Planar.SCPU.Ctx
