module

public import Diameter.StringPowers

@[expose] public section

/-!
# Packing a variable number of rows

Recovering all columns is charged on the representatives only. The
terms depending on every target are the comparison and rank searches.
-/

syntax "variable_cost" : tactic
macro_rules
  | `(tactic| variable_cost) =>
  `(tactic| (
    apply Diameter.Power.lift
    · power_count
    · with_reducible assumption
    first
    | decide
    | (try simp only [Diameter.Analysis.left,Diameter.Analysis.right,Nat.max_le,
          Nat.reduceAdd,Nat.reduceMul])
      repeat' apply And.intro <;> omega))

namespace Diameter.Analysis

open Names Cuts.Frame

variable {B k n h m b d e w t R p r s u x y : Nat} {a : Sizes} (base : Base B k)

include base

set_option maxRecDepth 3072 in
set_option maxHeartbeats 650000 in
open Opening.Panel in
theorem spelled {P N : Nat} (lo : Q ≤ u) (hi : u ≤ half)
    (rows : Power B N (2*u+2*Q)) (sites : Power B b u)
    (v : Power B x (E+2000)) (p : Power B P (2*E)) :
    Power B (explicitCost x N b k P) (3*u+2*Q+300) := by
  power_setup base
  have m : Power B (x*P) (4*E) := by closed_cost
  have fixed : Power B (b*N) (E+half+2*Q) := by
    apply Power.lift (sites.mul rows) base.two
    exact Nat.le_trans (Nat.add_le_add hi (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 hi) _)) (by decide)
  have r : Power B (RowPlan.cap k (b*N)) (2*E) := by
    unfold RowPlan.cap Rope.capacity
    closed_cost
  have j : Power B (RowPlan.maxValue (x*P) (b*N)) (6*E) := by
    unfold RowPlan.maxValue
    closed_cost
  clear fixed
  have t : Power B (maxTuple (RowPlan.cap k (b*N)) (2*RowPlan.maxValue (x*P) (b*N)))
      (32*E) := by
    unfold maxTuple pair
    closed_cost
  have := logarithms base t (by decide)
  unfold explicitCost readCost Cofacial.price Multiple.queryFee
    RowPlan.fee RowPlan.baseFee RowPlan.stepFee RowPlan.perEdit Probe.rate
    Rope.rowFee Rope.joinCost
  variable_cost

theorem local_rate (sites : Power B b half) :
    Power B (cmpRate b k) 32 := by
  power_setup base
  have := logarithms base sites (by decide)
  unfold cmpRate Strings.compareFee Strings.ropeFee
  closed_cost

set_option maxHeartbeats 700000 in
theorem name_fee (rows : Power B n x) (log : x ≤ 1152921504606846976)
    (width : Power B w p) (count : Power B r s) (fit : p+s ≤ x)
    (cmp : Power B d 32) (read : Power B e 5) :
    Power B (fee n w d e r k) (x+100) := by
  power_setup base
  have := logarithms base rows log
  unfold fee perRep Runs.bill Sort.budget
  variable_cost

theorem naming (sites : Power B b half) (rows : Power B n x) (log : x ≤ 1152921504606846976)
    (num : Power B m y) (width : Power B w p) (count : Power B r s) (fit : p+s ≤ x) :
    Power B (totalFee n m w (cmpRate b k) (5+k) r k) (x+y+130) := by
  power_setup base
  have := name_fee base rows log width count fit (local_rate base sites)
    (show Power B (5+k) 5 by closed_cost)
  unfold totalFee
  variable_cost

theorem dictionary (rows : Power B n x) (num : Power B m y)
    (types : Power B r s) (width : Power B w p) (fit : p+s+s ≤ x) :
    Power B (Cuts.deckCost n m r r w) (x+y+80) := by
  power_setup base
  unfold Cuts.deckCost Envelope.Dictionary.bill
  variable_cost

theorem divide (micro : Power B w (7*Q)) (names : Power B r (1434*Q))
    (small : Power B s (66*Q+Q/16)) (num : Power B m half) :
    Power B (divideCost r w s m (k+1)) (half+1460*Q) := by
  power_setup base
  have := logarithms base names (by decide)
  unfold divideCost Names.fee plainCost perRep Runs.bill Sort.budget
  closed_cost

theorem divide_one (num : Power B m u) :
    Power B (divideCost 1 1 1 m (k+1)) (u+120) := by
  power_setup base
  have : Power B (depth 1) 1 := Power.cap (by rw [show depth 1 = 1 by decide];omega)
  unfold divideCost Names.fee plainCost perRep Runs.bill Sort.budget
  variable_cost

end Diameter.Analysis
