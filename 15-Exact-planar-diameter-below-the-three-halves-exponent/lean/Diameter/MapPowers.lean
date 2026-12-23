module

public import Diameter.ScenePowers

@[expose] public section

/-!
# Costs of all layers of the diagram oracle and of the probes
-/

syntax "closed_cost" : tactic
macro_rules
  | `(tactic| closed_cost) =>
  `(tactic| (apply Diameter.Power.lift; power_count; with_reducible assumption; decide))

namespace Diameter.Analysis

open Opening Opening.Panel

variable {B k n h f m b r W x : Nat} (base : Base B k)
  (vertices : Power B n (E+5000)) (darts : Power B h (E+5000))
  (faces : Power B f (E+5000)) (rim : Power B b (E+5000))
  (num : Power B m (E+5000)) (names : Power B r x)
  (weight : Power B W weightPower)

include base

include vertices darts num in
theorem mssp : Power B (Cofacial.fee n h m k) (E+5100) := by
  power_setup base
  unfold Cofacial.fee Cofacial.limit Multiple.cost Multiple.size Multiple.fee
    Multiple.searchFee Sort.budget
  closed_cost

include darts num in
theorem pivots : Power B (Cofacial.limit h m k) (E+5100) := by
  power_setup base
  unfold Cofacial.limit Multiple.size
  closed_cost

include vertices darts faces num names in
theorem layers (fixed : x = 1 ∨ x = 1434*Q) : Power B (Layers.cost n h f m r k) (E+5500+x) := by
  power_setup base
  have := mssp base vertices darts num
  have := pivots base darts num
  unfold Layers.cost Layers.overhead Trees.prepFee Trees.convertCost Trees.volume
    Polygon.buildCost Masks.cost Climb.perLayer Cluster.overhead Cluster.labor
  rcases fixed with rfl|rfl <;> closed_cost

variable (v : Power B n (E+4000)) (e : Power B h (E+4000))
  (t : Power B f (E+4000)) (l : Power B b (E+4000)) (u : Power B m (E+4000))

include v e t l u names in
theorem fan (fixed : x = 1 ∨ x = 1434*Q) : Power B (Fan.cost n h f b m r k) (E+6500+x) := by
  power_setup base
  have := layers (n:=n+m) (h:=h+(b+b+(m+m+(m+m)))) (f:=f+(b+m)) (m:=m) base
    (by closed_cost) (by closed_cost) (by closed_cost) (by closed_cost) names fixed
  unfold Fan.cost Separator.sampleFee
  rcases fixed with rfl|rfl <;> closed_cost

include v e l weight in
theorem probes : Power B (Probe.bill n h b k W) (E+13*Q+6000) := by
  power_setup base
  have := mssp (n:=n+h) (h:=h+(h+h+(h+h))) base (by closed_cost) (by closed_cost) (m:=b) (by closed_cost)
  have := pivots (h:=h+(h+h+(h+h))) base (by closed_cost) (m:=b) (by closed_cost)
  unfold Probe.bill Probe.editCost Probe.fee Probe.limit Scatter.fee
  closed_cost

end Diameter.Analysis
