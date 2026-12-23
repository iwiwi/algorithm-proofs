module

public import Diameter.BlockPowers

@[expose] public section

/-!
# Query costs and exceptional rows

For a wide call the number of small blocks within a large one, the
number of bands, and the number of table options have different roles.
For a singleton call the only data-dependent threshold is bounded by
one plus the largest parent size.
-/

namespace Diameter.Analysis

open Cuts.Frame Opening.Panel

variable {B k m j N b A u : Nat} {a : Sizes} (base : Base B k)
include base

theorem diagram (e : u ≤ E) (num : Power B m u) :
    Power B (Fan.queryCost m k) (u+120) := by
  power_setup base
  unfold Fan.queryCost Polygon.diagramCost Polygon.rate Cluster.locateCost Polygon.signedCost
    Polygon.signalCost Layers.fee Cofacial.price Multiple.queryFee Polygon.pathCost
  rank_cost

theorem Wide.one (p : Wide B a) (num : Power B m (half-159*Q+loss B a.W+5002)) :
    Power B (oneCost k m a.scale) (half-11*Q+3*loss B a.W+12000) := by
  power_setup base
  have := diagram base (by scale_cases B a.W <;> decide) num
  have := p.bands base
  have steps : Power B a.scale.steps (148*Q+2*loss B a.W) := Nat.le_of_eq p.steps
  unfold oneCost Scene.searchCost peakCost Scene.trialCost boardCost Scatter.fee
  scale_cases B a.W <;> rank_cost

theorem Narrow.one (p : Narrow a) (e : u ≤ E) (num : Power B m u) :
    Power B (oneCost k m a.scale) (u+200) := by
  power_setup base
  have := diagram base e num
  have steps : a.scale.steps = 1 := p.steps
  rw [oneCost,Scene.searchCost,steps,p.bands]
  unfold peakCost Scene.trialCost boardCost Scatter.fee
  rank_cost

set_option maxHeartbeats 800000 in
theorem Wide.solve (p : Wide B a)
    (sites : Power B b (half-4*Q+loss B a.W+5000))
    (num : Power B m (half-159*Q+loss B a.W+5002)) (micro : Power B j (half-11*Q+3*loss B a.W+5002))
    (rows : Power B N (E+5000)) (classes : Power B A (1680*Q+6000)) :
    Power B (Scene.solveCost k a.Y b N a.R a.D A m j a.scale) (E+half-11*Q+3*loss B a.W) := by
  power_setup base
  have := p.y base
  have := p.names base
  have := p.threshold
  have small : Power B a.scale.names (66*Q+Q/16) := p.micro_names base
  have t : Power B a.scale.macroWidth (155*Q) := Nat.le_of_eq p.width
  have := p.options base
  have reach : Power B a.scale.extent (322*Q+Q/2+100) := by
    change Power B a.extent _
    rw [Sizes.extent,ite_eq_right (p.notOne base)]
    exact p.gaps base
  have per : Power B (1024*Growth.base (k+a.Y)^4) (5750*Q) := by
    unfold Growth.base
    rank_cost
  unfold Scene.solveCost Scene.setupCost Scene.rowCost Scene.prep sharedCost Scene.mountCost
    Inputs.cost Scatter.fee
  scale_cases B a.W <;> rank_cost

omit base in
theorem left (x y z : Nat) : max x y + z = max (x+z) (y+z) := by omega
omit base in
theorem right (x y z : Nat) : z + max x y = max (z+x) (z+y) := by omega

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
theorem Narrow.solve (p : Narrow a) (scale : Q ≤ u) (sites : Power B b u)
    (num : Power B m u) (micro : Power B j u) (rows : Power B N (2*u+2*Q))
    (d : Power B a.D (2*u+2*Q+1)) :
    Power B (Scene.solveCost k a.Y b N a.R a.D 1 m j a.scale) (3*u+2*Q+500) := by
  power_setup base
  have small : a.scale.names = 1 := p.micro_names
  have t : a.scale.macroWidth = 1 := p.width
  have reach : a.scale.extent = 0 := by simp [Sizes.scale,Sizes.extent,p.width]
  rw [Scene.solveCost,small,t,p.options,p.names,p.y,reach]
  have factor : Power B (Growth.base (k+7)) 3 := by unfold Growth.base;rank_cost
  unfold Scene.setupCost Scene.rowCost Scene.prep sharedCost Scene.mountCost Inputs.cost
    Scatter.fee
  apply Power.lift
  · power_count
  · assumption
  simp only [Q,Nat.reduceAdd,Nat.reduceMul] at scale ⊢
  simp only [left,right,Nat.max_le,Nat.reduceAdd]
  repeat' apply And.intro <;> omega

end Diameter.Analysis
