module
public import Planar.SAccess

@[expose] public section

namespace Planar.SCPU
open QPiece QCircuit QCircuit.Layout QSearch QArtificial QSettle
open scoped Classical
variable {V E : Type} {w : E → Nat} {n m W : Nat}

theorem path_limit (g : Graph V E) (vertices : Index V n) (edges : Index E m)
    (small : ∀ e, w e ≤ W)
    {s t : V} {a : Nat} (finite : Exact g w s t (some a)) : a ≤ n*W := by
  let es := QRepair.direct g w edges.list
  have h : Presents g w es := QRepair.direct_ok _ edges.all
  have le : ∀ e ∈ es, e.cost ≤ W := by
    intro e he
    obtain ⟨i,rfl⟩ := (h _).mp he
    exact small _
  have x := exact_unique (search_correct vertices.list vertices.all h s t) finite
  simpa only [vertices.length] using bound_iterate le s _ x

namespace Pane
variable (b : Pane) (fee : Nat)

def toll := fee*Code.scale b.pad b.cap + 2*b.pad
def capCost := b.p.h*b.toll fee

theorem maxDart (lim : Bounded b.p fee b.w) (e) : b.c.weight b.w e ≤ b.toll fee :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (lim e)) (Nat.le_of_lt (b.c.low_range _).2)

theorem maxPrice (lim : Bounded b.p fee b.w) (x y) : b.cost x y ≤ b.capCost fee :=
  Nat.le_trans (path_limit b.p.graph b.p.G.vertices b.p.G.darts (b.maxDart fee lim)
    (b.p.correct _ x y)) (Nat.mul_le_mul_right _ b.p.vertices)

end Pane

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
  {b : I → Pane} {fee : I → Nat}

structure PriceSize (G : Ctx I) (b : I → Pane) (fee : I → Nat) : Prop where
  darts : G.Count (fun i => (b i).p.h)
  pad : G.Count (fun i => (b i).pad)
  cap : G.Count (fun i => (b i).cap)
  cost : G.Count fee

theorem PriceSize.pull (p : G.PriceSize b fee) (a : Access G H f) :
    H.PriceSize (fun i => b (f i)) (fun i => fee (f i)) :=
  ⟨p.darts.pull a,p.pad.pull a,p.cap.pull a,p.cost.pull a⟩

theorem PriceSize.toll (p : G.PriceSize b fee) :
    G.Count (fun i => (b i).toll (fee i)) :=
  (p.cost.mul ((((Count.const _ 2).mul p.cap).add (Count.const _ 1)).mul p.pad)).add
    ((Count.const _ 2).mul p.pad)

theorem PriceSize.capCost (p : G.PriceSize b fee) :
    G.Count (fun i => (b i).capCost (fee i)) := p.darts.mul p.toll

theorem PriceSize.point (p : G.PriceSize b fee) (a : ∀ i, Bounded (b i).p (fee i) (b i).w)
    (x y : ∀ i, (b i).p.V) : G.Count (fun i => (b i).cost (x i) (y i)) :=
  p.capCost.mono (fun i => (b i).maxPrice _ (a i) _ _)

end Ctx
end Planar.SCPU
