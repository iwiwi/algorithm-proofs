module
public import Planar.SProbe

@[expose] public section

namespace Planar.SCPU
open Cell QCircuit QCircuit.Layout QPiece RTrace

namespace Deck
variable (d : Deck) (X : List d.V) (a b v : d.V)
noncomputable def rays :=
  pair (d.forward (d.want X) a) (pair (d.forward (d.want X) b) (d.reverse (d.want X) v))
noncomputable def trace :=
  pair (seq d.badge (d.posts X)) (pair (seq (fun x => nat (d.b.a.v x)) (d.exposed X)) (d.rays X a b v))
end Deck

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {d : I → Deck}
  {X : ∀ i, List (d i).V} {t : I → Nat} {a b v y : ∀ i, (d i).V}

noncomputable abbrev Shown (d : I → Deck) (X : ∀ i, List (d i).V) (v : ∀ i, (d i).V) :=
  ∀ i, (d i).C.visible ((d i).want (X i)) (v i)
abbrev Named (G : Ctx I) (d : I → Deck) (v : ∀ i, (d i).V) :=
  G.Idx (fun i => (d i).b.a.v (v i))

structure ReadyAt (G : Ctx I) (d : I → Deck) (X : ∀ i, List (d i).V) (t : I → Nat) : Prop where
  route : G.Route d X
  cost : G.Bound (fun i => (d i).C.len+(d i).C.dimension) t
  count : G.Count t
  bag : G.Fast (fun i => (d i).messages (X i))

theorem ReadyAt.pull (u : G.ReadyAt d X t) (h : Access G H f) :
    H.ReadyAt (fun j => d (f j)) (fun j => X (f j)) (fun j => t (f j)) :=
  ⟨u.route.pull h,u.cost.pull h,u.count.pull h,u.bag.pull h⟩

theorem ReadyAt.ready (u : G.ReadyAt d X t) : G.Ready d X t :=
  u.route.ready u.bag u.cost u.count

theorem ReadyAt.rays (u : G.ReadyAt d X t) (a₁ : Shown d X a) (b₁ : Shown d X b)
    (v₁ : Shown d X v) (k : G.Named d a) (l : G.Named d b) (m : G.Named d v) :
    G.Paid (fun i => (d i).rays (X i) (a i) (b i) (v i)) t :=
  (u.ready.forward (s:=a) a₁ k).pair ((u.ready.forward (s:=b) b₁ l).pair
    (u.ready.reverse (s:=v) v₁ m))

theorem ReadyAt.trace (u : G.ReadyAt d X t) (a₁ : Shown d X a) (b₁ : Shown d X b)
    (v₁ : Shown d X v) (k : G.Named d a) (l : G.Named d b) (m : G.Named d v) :
    G.Paid (fun i => (d i).trace (X i) (a i) (b i) (v i)) t := by
  let Y i := seq (d i).badge ((d i).posts (X i))
  let K := G.extend Y
  have e : Access G K id := (Access.refl G).ext
  have p : K.Posts d X := ⟨u.route.pull e,K.here.right⟩
  apply (u.route.posts u.cost).bind
  exact (K.here.right.paid _).pair ((p.exposed.weaken (u.route.postCost u.cost)).pair
    ((u.rays a₁ b₁ v₁ k l m).pull e))

structure Traced (G : Ctx I) (d : I → Deck) (X : ∀ i, List (d i).V) (t : I → Nat)
    (a b v : ∀ i, (d i).V) : Prop where
  ready : G.ReadyAt d X t
  sa : Shown d X a
  sb : Shown d X b
  sv : Shown d X v
  aKey : G.Named d a
  bKey : G.Named d b
  vKey : G.Named d v
  data : G.Fast (fun i => (d i).trace (X i) (a i) (b i) (v i))

theorem Traced.pull (u : G.Traced d X t a b v) (h : Access G H f) :
    H.Traced (fun j => d (f j)) (fun j => X (f j)) (fun j => t (f j))
      (fun j => a (f j)) (fun j => b (f j)) (fun j => v (f j)) :=
  ⟨u.ready.pull h,fun _ => u.sa _,fun _ => u.sb _,fun _ => u.sv _,Idx.pull u.aKey h,
    Idx.pull u.bKey h,Idx.pull u.vKey h,u.data.pull h⟩

theorem Traced.posts (u : G.Traced d X t a b v) : G.Posts d X := ⟨u.ready.route,u.data.left⟩
theorem Traced.all (u : G.Traced d X t a b v) : G.Names d (fun i => (d i).exposed (X i)) :=
  ⟨u.ready.route.family.code,u.data.right.left⟩

theorem Traced.left (u : G.Traced d X t a b v) :
    G.Fast (fun i => (d i).forward ((d i).want (X i)) (a i)) := u.data.right.right.left
theorem Traced.right (u : G.Traced d X t a b v) :
    G.Fast (fun i => (d i).forward ((d i).want (X i)) (b i)) := u.data.right.right.right.left
theorem Traced.back (u : G.Traced d X t a b v) :
    G.Fast (fun i => (d i).reverse ((d i).want (X i)) (v i)) := u.data.right.right.right.right

theorem Family.fromAt (u : G.Family d) (z : G.Fast (fun i => (d i).forward ((d i).want (X i)) (a i)))
    (h : Shown d X y) (m : G.Named d y) :
    G.Idx (fun i => (d i).b.cost (a i) (y i)) :=
  ⟨(z.get m).same (fun i => (d i).from_entry _ _ (h i)),u.price.point (fun i => (d i).bd) a y⟩
theorem Family.toAt (u : G.Family d) (z : G.Fast (fun i => (d i).reverse ((d i).want (X i)) (v i)))
    (h : Shown d X y) (m : G.Named d y) :
    G.Idx (fun i => (d i).b.cost (y i) (v i)) :=
  ⟨(z.get m).same (fun i => (d i).to_entry _ _ (h i)),u.price.point (fun i => (d i).bd) y v⟩

theorem Traced.backAt (u : G.Traced d X t a b v) (h : Shown d X y) (m : G.Named d y) :
    G.Idx (fun i => (d i).b.cost (y i) (v i)) :=
  u.ready.route.family.toAt u.back h m

theorem Traced.common (u : G.Traced d X t a b v) (h : Shown d X y) (m : G.Named d y) :
    G.Check (fun i => Common (d i).b.cost (a i) (b i) (v i) (y i)) := by
  have z := u.ready.route.family
  have q := u.backAt h m
  exact (Check.eq (z.fromAt u.left u.sv u.vKey) ((z.fromAt u.left h m).add q)).and
    (Check.eq (z.fromAt u.right u.sv u.vKey) ((z.fromAt u.right h m).add q))

theorem Traced.joint (u : G.Traced d X t a b v) :
    G.Paid (fun i => nat ((d i).b.a.v ((d i).joint (X i) (a i) (b i) (v i)))) t := by
  have r := u.all
  have p := u.pull r.access
  let L i := (d i).exposed (X i)
  have h : Shown (fun j : Item L => d j.i) (fun j => X j.i) Item.x :=
    fun j => ((d j.i).covers _ _).mp j.mem
  have m : G.Codes (A:=fun i => (d i).V) (fun i x => (d i).b.cost x (v i)) :=
    ⟨_,u.ready.route.family.price.capCost,fun i x => (d i).b.maxPrice _ (d i).bd x _⟩
  refine (r.winner (fun i => Common (d i).b.cost (a i) (b i) (v i))
    (fun i x => (d i).b.cost x (v i)) v u.vKey (u.backAt u.sv u.vKey)
    (p.common h r.code) (p.backAt h r.code) m).weaken ?_
  exact (u.ready.route.postCost u.ready.cost).shrink (by simp [Deck.exposed])

end Ctx
end Planar.SCPU
