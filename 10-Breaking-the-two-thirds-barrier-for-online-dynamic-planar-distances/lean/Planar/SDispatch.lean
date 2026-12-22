module
public import Planar.SRequest

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QPiece

variable {I J : Type} {G : Ctx I} {H : Ctx J} {r : J → I}
    {d : I → Deck} {X : ∀ i, List (d i).V} {j : ∀ i, (d i).C.I} {t : I → Nat}

abbrev Tags (G : Ctx I) (d : I → Deck) (L : ∀ i, List (d i).C.I) :=
  G.Roster (A:=fun i => (d i).C.I) (fun i => (d i).tag) L

structure Family (G : Ctx I) (d : I → Deck) : Prop where
  price : G.PriceSize (fun i => (d i).b) (fun i => (d i).fee)
  code : G.Codes (A:=fun i => (d i).V) (fun i => (d i).b.a.v)
  all : G.Tags d (fun i => (d i).children)
  length : G.Count (fun i => (d i).C.len)
  total : G.Idx (fun i => (d i).C.dimension)
  loc : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃r : J → I⦄ ⦃x : ∀ l, (d (r l)).V⦄, Access G H r →
    H.Idx (fun l => (d (r l)).b.a.v (x l)) → H.Idx (fun l => (d (r l)).tag ((d (r l)).loc (x l)))
  member : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃r : J → I⦄ ⦃j : ∀ l, (d (r l)).C.I⦄, Access G H r →
    H.Idx (fun l => (d (r l)).tag (j l)) →
    H.Window (fun l => (d (r l)).child (j l)) ∧
    H.Fast (fun l => seq (fun x => nat (((d (r l)).a (j l)).v x)) ((d (r l)).a (j l)).marks)

theorem Family.pull (z : G.Family d) (q : Access G H r) : H.Family (fun l => d (r l)) :=
  ⟨z.price.pull q,z.code.pull q,z.all.pull q,z.length.pull q,z.total.pull q,
    fun ⦃_ _ _ _⦄ h => z.loc (q.comp h),fun ⦃_ _ _ _⦄ h => z.member (q.comp h)⟩

structure Route (G : Ctx I) (d : I → Deck) (X : ∀ i, List (d i).V) : Prop where
  family : G.Family d
  src : G.Names d X
  few : G.Small (fun i => (X i).length)

theorem Route.pull (z : G.Route d X) (q : Access G H r) :
    H.Route (fun l => d (r l)) (fun l => X (r l)) :=
  ⟨z.family.pull q,z.src.pull q,z.few.pull q⟩

theorem Family.closed (z : G.Family d) : G.Route d (fun _ => []) :=
  ⟨z,Roster.empty z.code,Small.const _ 0⟩

theorem Route.count (z : G.Route d X) : G.Idx (fun i => (X i).length) :=
  ⟨(z.src.size z.few.count).quick z.few,z.few.count⟩

theorem Route.localIndex (z : G.Route d X) :
    (G.atKey (A:=fun i => (d i).V) (fun i => (d i).b.a.v) X).Idx
      (fun i => (d i.i).tag ((d i.i).loc i.x)) :=
  z.family.loc (x:=fun i : Item (A:=fun q => (d q).V) X => i.x) z.src.access z.src.code

theorem Route.keys (z : G.Route d X) : G.Tags d (fun i => (d i).request (X i)) :=
  ⟨z.family.all.name,(z.src.map (B:=fun i => (d i).C.I) (fun i => (d i).tag)
    (fun i => (d i).loc) z.localIndex).quick z.few⟩

theorem Route.short (z : G.Route d X) : G.Small (fun i => ((d i).request (X i)).length) :=
  z.few.le (by simp [Deck.request])

theorem Route.extras (z : G.Route d X) (k : G.Idx (fun i => (d i).tag (j i))) :
    G.Roster (A:=fun i => (d i).C.V (j i)) (fun i => ((d i).a (j i)).v)
      (fun i => (d i).extras (X i) (j i)) := by
  have w := (z.family.member (j:=j) (Access.refl G) k).1
  refine ⟨w.survey.name,?_⟩
  have f := z.src.keep (fun i => (d i).routed (j i)) (z.localIndex.eq (k.pull z.src.access))
  exact (f.quick z.few).same (fun i => ((d i).print_extra ..).symm)

theorem Route.opened (z : G.Route d X)
    (bag : G.Fast (fun i => (d i).messages (X i))) (k : G.Idx (fun i => (d i).tag (j i))) :
    G.Opened (fun i => (d i).child (j i)) (fun i => (d i).extras (X i) (j i)) := by
  have w := (z.family.member (j:=j) (Access.refl G) k).1
  have p := z.family.price
  have q : G.PriceSize (fun i => (d i).child (j i)) (fun i => (d i).fee) :=
    ⟨w.survey.h.2,p.pad,p.cap,p.cost⟩
  apply w.openWith q (fun i => (d i).C.bound (d i).bd _) _ (z.extras (j:=j) k)
    (z.few.le (fun i => (d i).short ..))
  exact (bag.get k).same (fun i => (d i).received ..)

theorem Route.assemble (z : G.Route d X) (bag : G.Fast (fun i => (d i).messages (X i))) :
    G.Aisle (d:=d) (S:=fun i => (d i).want (X i))
      (A:=fun i => (d i).C.visible ((d i).want (X i))) (fun i => (d i).crop (X i)) := by
  refine ⟨z.family.all.name,z.family.code,z.family.all.list,?_⟩
  intro J H r j q _ k
  exact ⟨(z.pull q).opened (j:=j) (bag.pull q) k,(z.family.member (j:=j) q k).2⟩

abbrev Ready (G : Ctx I) (d : I → Deck) (X : ∀ i, List (d i).V) (t : I → Nat) :=
  G.Whole (d:=d) (S:=fun i => (d i).want (X i)) (fun i => (d i).crop (X i))
    (fun i => (X i).length+(d i).C.dimension) t

theorem Route.ready (z : G.Route d X) (bag : G.Fast (fun i => (d i).messages (X i)))
    (h : G.Bound (fun i => (d i).C.len+(d i).C.dimension) t) (a : G.Count t) : G.Ready d X t :=
  ⟨z.assemble bag,z.family.price,z.count.add z.family.total,fun i => (d i).cap _,
    (Bound.constant z.few).add (h.shrink (fun _ => Nat.le_add_left ..)),
    h.shrink (fun i => Nat.le_of_eq ((d i).work _)),a⟩

theorem Family.ready (z : G.Family d)
    (h : G.Bound (fun i => (d i).C.len+(d i).C.dimension) t) (a : G.Count t) :
    G.Ready d (fun _ => []) t :=
  z.closed.ready G.null h a


variable {b : I → Pane}

def Expose (G : Ctx I) (b : I → Pane) (t : I → Nat) :=
  ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃r : J → I⦄ ⦃X : ∀ l, List (b (r l)).p.V⦄, Access G H r →
    H.Roster (A:=fun l => (b (r l)).p.V) (fun l => (b (r l)).a.v) X →
    H.Small (fun l => (X l).length) →
    H.Paid (fun l => (b (r l)).fringe (X l)) (fun l => t (r l))

theorem Expose.pull (z : G.Expose b t) (q : Access G H r) :
    H.Expose (fun i => b (r i)) (fun i => t (r i)) :=
  fun ⦃_ _ _ _⦄ h => z (q.comp h)

def ExposeEach (G : Ctx I) (d : I → Deck) (t : I → Nat) :=
  ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃r : J → I⦄ ⦃j : ∀ l, (d (r l)).C.I⦄, Access G H r →
    H.Idx (fun l => (d (r l)).tag (j l)) →
    H.Expose (fun l => (d (r l)).child (j l)) (fun l => t (r l))

theorem ExposeEach.pull (z : G.ExposeEach d t) (q : Access G H r) :
    H.ExposeEach (fun i => d (r i)) (fun i => t (r i)) :=
  fun ⦃_ _ _ _⦄ h => z (q.comp h)

theorem Route.messages (z : G.Route d X) (q : G.ExposeEach d t) :
    G.Paid (fun i => (d i).messages (X i)) t := by
  apply z.keys.few (t:=t) (fun i j => ((d i).child j).fringe ((d i).extras (X i) j)) _ z.short
  let L := fun i => (d i).request (X i)
  let U := Item (A:=fun i => (d i).C.I) L
  let K := G.atKey (A:=fun i => (d i).C.I) (fun i => (d i).tag) L
  have a := q (j:=fun i : U => i.x) z.keys.access z.keys.code
  have p := z.pull z.keys.access
  exact a (X:=fun i : U => (d i.i).extras (X i.i) i.x) (Access.refl K)
    (p.extras (j:=fun i : U => i.x) z.keys.code)
    (p.few.le (fun i => (d i.i).short ..))

theorem Family.expose (z : G.Family d) (q : G.ExposeEach d t)
    (m : G.Names d (fun i => (d i).b.a.marks))
    (h : G.Bound (fun i => (d i).C.len+(d i).C.dimension) t) (a : G.Count t) :
    G.Expose (fun i => (d i).b) t := by
  intro J H r X u l s
  have p : H.Route (fun i => d (r i)) X := ⟨z.pull u,l,s⟩
  apply (p.messages (q.pull u)).bind
  let K := H.extend (fun i => (d (r i)).messages (X i))
  have f : Access H K id := (Access.refl H).ext
  have w := (p.pull f).ready K.here.right (h.pull (u.comp f)) (a.pull (u.comp f))
  exact w.fringe (X:=X) (l.pull f) s (fun _ _ v => Or.inl v) (m.pull (u.comp f))

theorem Route.answer (z : G.Route d X) (q : G.ExposeEach d t)
    (h : G.Bound (fun i => (d i).C.len+(d i).C.dimension) t) (a : G.Count t)
    {x y : ∀ i, (d i).V} (s : ∀ i, x i ∈ X i) (v : ∀ i, y i ∈ X i)
    (m : G.Idx (fun i => (d i).b.a.v (x i))) (n : G.Idx (fun i => (d i).b.a.v (y i))) :
    G.Paid (fun i => nat ((d i).b.cost (x i) (y i))) t := by
  apply (z.messages q).bind
  let K := G.extend (fun i => (d i).messages (X i))
  have f : Access G K id := (Access.refl G).ext
  have w := (z.pull f).ready K.here.right h a
  exact w.distance (s:=x) (x:=y) (fun i => Or.inl (s i)) (fun i => Or.inl (v i))
    (m.pull f) (n.pull f)

end Planar.SCPU.Ctx
