module
public import Planar.SSearch

@[expose] public section

namespace Planar.SCPU
open QPiece QCircuit Cell

namespace Deck
variable (d : Deck) (S : d.V → Prop) (s : d.V)

noncomputable def namesAt := d.b.p.G.vertices.select (d.C.visible S)
noncomputable def forward := sparse d.b.a.v (fun x => nat (d.b.cost s x)) (d.namesAt S)
noncomputable def reverse := sparse d.b.a.v (fun x => nat (d.b.cost x s)) (d.namesAt S)

theorem from_entry {x} (u : d.C.visible S x) :
    Trie.get (d.forward S s) (d.b.a.v x) = nat (d.b.cost s x) :=
  sparse.entry d.b.a.inj ((d.b.p.G.vertices.mem _ _).mpr u) _

theorem to_entry {x} (u : d.C.visible S x) :
    Trie.get (d.reverse S s) (d.b.a.v x) = nat (d.b.cost x s) :=
  sparse.entry d.b.a.inj ((d.b.p.G.vertices.mem _ _).mpr u) _

theorem length_names : (d.namesAt S).length ≤ d.b.p.G.vertices.count S + d.C.dimension := by
  rw [namesAt,d.b.p.G.vertices.len];exact d.C.count_all _

end Deck

namespace Ctx

variable {I J : Type} {G : Ctx I} {H : Ctx J} {r : J → I}
    {d : I → Deck} {S : ∀ i, (d i).V → Prop}
    {c : ∀ i, Crop (d i) (S i) ((d i).C.visible (S i))}
    {s x : ∀ i, (d i).V} {t k : I → Nat}

structure Whole (G : Ctx I) {d : I → Deck} {S : ∀ i, (d i).V → Prop}
    (c : ∀ i, Crop (d i) (S i) ((d i).C.visible (S i))) (k t : I → Nat) : Prop where
  aisle : G.Aisle c
  cost : G.PriceSize (fun i => (d i).b) (fun i => (d i).fee)
  cards : G.Idx k
  cap : ∀ i, ((d i).namesAt (S i)).length ≤ k i
  limit : G.Bound k t
  bill : G.Bound (fun i => (c i).work) t
  count : G.Count t

theorem Whole.pull (p : G.Whole c k t) (a : Access G H r) :
    H.Whole (d:=fun j => d (r j)) (S:=fun j => S (r j)) (fun j => c (r j))
      (fun j => k (r j)) (fun j => t (r j)) :=
  ⟨p.aisle.pull a,p.cost.pull a,p.cards.pull a,fun _ => p.cap _,p.limit.pull a,
    p.bill.pull a,p.count.pull a⟩

theorem Whole.forward (p : G.Whole c k t) (u : ∀ i, (d i).C.visible (S i) (s i))
    (a : G.Idx (fun i => (d i).b.a.v (s i))) :
    G.Paid (fun i => (d i).forward (S i) (s i)) t := by
  have j := (p.aisle.job (fun i v w => v = s i ∧ w = 0)).weaken p.bill
  exact j.single (s:=s) (δ:=fun i => (d i).b.cost (s i)) (X:=fun i => (d i).namesAt (S i))
    p.count a (fun i => (d i).forth _ (u i)) (fun i => (d i).b.p.G.vertices)
    (fun i => (d i).seeds _ (u i)) (fun i _ _ => (d i).b.maxPrice _ (d i).bd _ _)
    p.cost.capCost (fun i => (d i).b.p.G.vertices.distinct _)
    (fun i => (d i).b.p.G.vertices.mem _) p.cap p.cards p.limit

theorem Whole.reverse (p : G.Whole c k t) (u : ∀ i, (d i).C.visible (S i) (s i))
    (a : G.Idx (fun i => (d i).b.a.v (s i))) :
    G.Paid (fun i => (d i).reverse (S i) (s i)) t := by
  have j := ((p.aisle.job (fun i v w => v = s i ∧ w = 0)).weaken p.bill).flip
  exact j.single (s:=s) (δ:=fun i v => (d i).b.cost v (s i)) (X:=fun i => (d i).namesAt (S i))
    p.count a (fun i => (d i).back _ (u i)) (fun i => (d i).b.p.G.vertices)
    (fun i => (d i).seeds _ (u i)) (fun i _ _ => (d i).b.maxPrice _ (d i).bd _ _)
    p.cost.capCost (fun i => (d i).b.p.G.vertices.distinct _)
    (fun i => (d i).b.p.G.vertices.mem _) p.cap p.cards p.limit

theorem Whole.distance (p : G.Whole c k t) (u : ∀ i, (d i).C.visible (S i) (s i))
    (v : ∀ i, (d i).C.visible (S i) (x i))
    (a : G.Idx (fun i => (d i).b.a.v (s i))) (m : G.Idx (fun i => (d i).b.a.v (x i))) :
    G.Paid (fun i => nat ((d i).b.cost (s i) (x i))) t := by
  apply (p.forward (s:=s) u a).finish
  exact ((localVal ..).get (m.ext _)).same (fun i => (d i).from_entry _ _ (v i))

end Ctx
end Planar.SCPU
