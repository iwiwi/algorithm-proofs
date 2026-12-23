module

public import Diameter.MapPowers

@[expose] public section

/-!
# Accounting for every edit and every retained version

The magnitude bound P only affects the keys of persistent nodes.
The number of probes depends on the much smaller genuine weight W.
-/

namespace Diameter.Analysis

open Opening.Panel

variable {B k n h m b W P M N : Nat} (base : Base B k)
  (v : Power B n (E+4000)) (e : Power B h (E+4000))
  (rim : Power B m (E+4000)) (sites : Power B b half)
  (weight : Power B W weightPower) (high : Power B P (2*E))

include base

theorem logarithms {x u : Nat} (y : Power B x u) (p : u ≤ 1152921504606846976) :
    Power B (depth x) 3 := y.steps (Nat.le_trans p base.big) base.two

include v e in
theorem forest : Power B (SignalForest.fee n h k) (E+4300) := by
  power_setup base
  have := logarithms base v (by decide)
  unfold SignalForest.fee Seeded.fee Sort.budget Scatter.fee
  closed_cost

include e rim sites weight in
theorem edits : Power B (entries b h m k W) (E+13*Q+5300) := by
  power_setup base
  have := pivots (h:=h+(h+h+(h+h))) (m:=m) base (by closed_cost) (by closed_cost)
  unfold entries Probe.size Probe.limit
  closed_cost

include v in
theorem history (mag : Power B M (4*E)) (changes : Power B N (E+13*Q+5300)) :
    Power B (RowPlan.fee n k M N) (E+13*Q+5600) := by
  power_setup base
  have r : Power B (RowPlan.cap k N) (2*E) := by
    unfold RowPlan.cap Rope.capacity
    closed_cost
  have p : Power B (RowPlan.maxValue M N) (6*E) := by
    unfold RowPlan.maxValue
    closed_cost
  have j : Power B (maxTuple (RowPlan.cap k N) (2*RowPlan.maxValue M N)) (32*E) := by
    unfold maxTuple pair
    closed_cost
  have := logarithms base j (by decide)
  unfold RowPlan.fee RowPlan.baseFee RowPlan.stepFee RowPlan.perEdit Probe.rate
    Rope.rowFee Rope.joinCost
  closed_cost

include v e rim sites weight high in
theorem strings : Power B (stringCost n h m b k P W) (E+13*Q+6200) := by
  power_setup base
  have := forest base v e
  have := probes base weight v e rim
  have a : Power B (ceiling n P W) (4*E) := by unfold ceiling;closed_cost
  have := history base v a (edits base e rim sites weight)
  unfold stringCost scriptCost Cofacial.price Multiple.queryFee
  closed_cost

end Diameter.Analysis
