module

public import Diameter.PaddingPrices

@[expose] public section

/-!
# Discharging the price and sign hypotheses
-/

namespace Diameter.Analysis

open Planar.QCircuit Multiple Opening

variable {V D F : Type} {A : Layout V D} {face : D → F} {w : D → Int}
  {W n h f B k : Nat} {δ : V → V → Int} (p : Padded A w W)

def genuineMetric (δ : V → V → Int) (x y : p.o.Point) := δ (p.back x) (p.back y)

theorem real (metric : Realizes (network A w) δ) :
    Realizes p.o.original (genuineMetric p δ) := by
  intro x y
  have e := (p.keep.dist ..).mp (metric (p.back x) (p.back y))
  rw [p.keep.right,p.keep.right] at e
  exact e

theorem preserved_nonnegative (pos : ∀ d, 0 ≤ w d) : ∀ x y c, p.o.original x y c → 0 ≤ c := by
  intro x y c t
  have s := p.keep.arcs (p.back x) (p.back y) c
  rw [p.keep.right,p.keep.right] at s
  obtain ⟨d,_,_,rfl⟩ := s.mpr t
  exact pos d

variable (d : D) (env : Environment B k W p.n p.h p.f n)

include d env in
theorem arc_price (e : p.Y) : p.o.w e ≤ (B^(2*E) : Nat) := by
  refine Int.le_trans (p.marked.cap e) (Int.ofNat_le.mpr ?_)
  have b := env.space.toBase
  power_setup b
  have := env.weight
  have := env.size.vertices.down (heights p d (p.G.vertex e))
  have := env.size.vertices.down (heights p d (p.G.End e))
  change Power B _ (2*E)
  closed_cost

include env in
theorem priceTotal : (p.n+p.h)*B^(2*E) ≤ B^(4*E) := by
  power_setup env.space.toBase
  have := env.size.vertices
  have := env.size.darts
  change Power B _ (4*E)
  closed_cost

include d env in
theorem supplied (I : Index V n) (metric : Realizes (network A w) δ)
    (pos : ∀ d, 0 ≤ w d) (bonus : Reward V) (small : bonus.Bounds (B^(4*E))) :
    Costs p.o (genuineMetric p δ) (bonus.along p.back) (largeBlocks B W) p.height p.n p.h := by
  refine ⟨real p metric,p.marked,p.exact,preserved_nonnegative p pos,?_,small.along p.back,arc_price p d env,
    priceTotal p env⟩
  intro x y
  have t := (real p metric x y).1.nonnegative (preserved_nonnegative p pos)
  have l := (real p metric).bounded (genuineIndex p I) p.marked.genuine x y
  have m : n*W ≤ B^(4*E) := by
    power_setup env.space.toBase
    have := env.size.vertices.down env.num
    have := env.weight
    change Power B _ (4*E)
    closed_cost
  change (genuineMetric p δ x y).natAbs ≤ B^(4*E)
  omega

end Diameter.Analysis
