module
public import Planar.SSeeded

@[expose] public section

namespace Planar.SCPU
open QPiece QCircuit QCircuit.Layout QFast QSettle Cell

namespace Deck
variable (d : Deck) (S : d.V → Prop) (L : List d.V) (x y : d.V)

def ceiling := d.b.capCost d.fee
noncomputable def initial (s : d.V) := d.ceiling - d.b.cost s x
noncomputable def score := d.bestAt L (d.initial x)
noncomputable def firstPass := pair (d.forward S x) (d.reverse S x)
noncomputable def signal := sparse d.b.a.v (fun y => nat (d.score L x y)) (d.namesAt S)
noncomputable def report := pair (d.firstPass S x) (d.signal S L x)

theorem score_le (nz : L ≠ []) : d.score L x y ≤ d.ceiling+d.ceiling :=
  d.limited L _ (fun _ _ => Nat.sub_le ..) nz _

theorem score_eq (nz : L ≠ []) :
    d.score L x y = d.ceiling+d.b.cost x y ↔ ∀ s ∈ L, Via d.b.cost y s x := by
  constructor
  · intro q s m
    have b := Minimum.le L (fun a => d.initial x a + d.b.cost a y) s m
    have l : d.b.cost s x ≤ d.ceiling := d.b.maxPrice _ d.bd _ _
    have r : d.b.cost s y ≤ d.b.cost s x+d.b.cost x y := d.b.model.E.triangle _ _ _
    change d.score L x y ≤ d.ceiling-d.b.cost s x + d.b.cost s y at b
    unfold Via;omega
  · intro p
    obtain ⟨s,m,h⟩ := (Minimum.best L (fun a => d.initial x a + d.b.cost a y) nz).1
    have l : d.b.cost s x ≤ d.ceiling := d.b.maxPrice _ d.bd _ _
    have r := p s m
    change d.ceiling-d.b.cost s x+d.b.cost s y = d.score L x y at h
    unfold Via at r;omega

theorem entry_score (m : d.C.visible S y) :
    Trie.get (d.signal S L x) (d.b.a.v y) = nat (d.score L x y) :=
  sparse.entry d.b.a.inj ((d.b.p.G.vertices.mem _ _).mpr m) _

end Deck

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {d : I → Deck}
    {S : ∀ i, (d i).V → Prop}
    {c : ∀ i, Crop (d i) (S i) ((d i).C.visible (S i))}
    {k t : I → Nat} {x y : ∀ i, (d i).V} {L : ∀ i, List (d i).V}

theorem PriceSize.limit {b : I → Pane} {fee}
    (u : G.PriceSize b fee)
    (h : G.Idx (fun i => (b i).p.h)) (p : G.Idx (fun i => (b i).pad))
    (k : G.Idx (fun i => (b i).cap)) (v : G.Idx fee) :
    G.Idx (fun i => (b i).capCost (fee i)) :=
  ⟨(h.mul ((v.mul (k.timesTwoPlus.mul p)).add p.timesTwo)).1,u.capCost⟩

theorem Whole.firstPass (u : G.Whole c k t) (v : ∀ i, (d i).C.visible (S i) (x i))
    (m : G.Named d x) :
    G.Paid (fun i => (d i).firstPass (S i) (x i)) t :=
  (u.forward (s:=x) v m).pair (u.reverse (s:=x) v m)

theorem Whole.signal (u : G.Whole c k t) (r : G.Names d L)
    (h : ∀ i s, s ∈ L i → (d i).C.visible (S i) s)
    (v : ∀ i, L i ≠ []) (z : G.Bound (fun i => (L i).length) t)
    (m : G.Named d x) (l : G.Idx (fun i => (d i).ceiling))
    (p : G.Fast (fun i => (d i).reverse (S i) (x i))) :
    G.Paid (fun i => (d i).signal (S i) (L i) (x i)) t := by
  let q i := (d i).initial (x i)
  have g := (u.aisle.job (fun i a b => a ∈ L i ∧ q i a = b)).weaken u.bill
  have a : (G.atKey (fun i => (d i).b.a.v) L).Idx
      (fun j => (d j.i).b.cost j.x (x j.i)) :=
    ⟨((p.pull r.access).get r.code).same
      (fun j => (d j.i).to_entry _ _ (h j.i j.x j.mem)),
      (u.cost.pull r.access).point (fun j => (d j.i).bd) Item.x (fun j => x j.i)⟩
  refine g.multiple (s:=x) (δ:=fun i => (d i).score (L i) (x i))
    (X:=fun i => (d i).namesAt (S i)) (L:=L) (r:=fun i s => some (q i s)) u.count m
    (fun i => ((d i).seeded _ _ _ (h i) (v i)).validSearch)
    (fun i => (d i).b.p.G.vertices) (fun i => (d i).sources _ _ _ (h i)) ?_ z
    (fun _ _ _ => Nat.sub_le ..) l.2 (fun i y _ => (d i).score_le _ _ y (v i))
    (l.2.add l.2) (fun i => (d i).b.p.G.vertices.distinct _)
    (fun i => (d i).b.p.G.vertices.mem _) u.cap u.cards u.limit
  exact (r.items _ (r.code.1.pair ((l.pull r.access).sub a).1)).weaken z

theorem Whole.report (u : G.Whole c k t) (r : G.Names d L)
    (h : ∀ i s, s ∈ L i → (d i).C.visible (S i) s)
    (v : ∀ i, L i ≠ []) (z : G.Bound (fun i => (L i).length) t)
    (p : ∀ i, (d i).C.visible (S i) (x i)) (m : G.Named d x)
    (l : G.Idx (fun i => (d i).ceiling)) :
    G.Paid (fun i => (d i).report (S i) (L i) (x i)) t := by
  let U := G.extend (fun i => (d i).firstPass (S i) (x i))
  have a : Access G U id := (Access.refl G).ext
  exact (u.firstPass p m).bind ((U.here.right.paid _).pair
    ((u.pull a).signal (x:=x) (r.pull a) h v z (Idx.pull m a) (l.pull a) U.here.right.right))

end Ctx
end Planar.SCPU
