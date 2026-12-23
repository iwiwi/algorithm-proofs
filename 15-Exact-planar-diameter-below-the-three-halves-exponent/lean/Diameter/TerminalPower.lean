module

public import Diameter.Exponents

@[expose] public section

/-!
# Terminal search and the global row dictionary

The explicit input stage scales with the width times the total number
of terminal occurrences. Only realized profiles pay for support tables.
-/

namespace Diameter.Analysis

open Tiny Search Search.SeedArray Names

variable {B k W v N z t R w U b m p : Nat} (base : Base B k)
  (size : Power B v (E+5000))
  (pieces : Power B N (E-14*Q+5000))
  (region : Power B z (14*Q))
  (ports : Power B t (7*Q+5000))
  (radius : Power B R (radiusPower B W))
  (wide : Power B w (155*Q))
  (names : Power B p (1434*Q))
  (sites : Power B b (half-4*Q+loss B W+5000))
  (blocks : Power B m (half-159*Q+loss B W+5002))

include base

include size pieces ports in
theorem ranks : Power B (ranksCost v k t N) (E+6000) := by
  power_setup base
  unfold ranksCost Scatter.fee Enumeration.fee
  rank_cost

include pieces ports region in
theorem component : Power B (componentFee z t N k) (E+40*Q) := by
  power_setup base
  unfold componentFee linkFee blockFee Strong.fee Strong.adjCost Scatter.fee
    Strong.twoFee Strong.per Strong.unitFee
  rank_cost

include pieces ports radius region sites in
theorem terminal : Power B (columnPrice z t R k N b) (E+half-11*Q+3*loss B W+25000) := by
  power_setup base
  unfold columnPrice blockFee fullBill Incidence.budget buildFee singleFee perQuery
    Law.notifyFee Memo.fee Memo.overhead Memo.missPrice solveFee
    Memo.maxEntries Profiles.length matrixCost saveCost
  scale_cases B W <;> rank_cost

include pieces wide ports names in
theorem library_bill : Power B (libraryPrice (t*N) w p k) (E+148*Q+12000) := by
  power_setup base
  unfold libraryPrice fee plainCost perRep Runs.bill Sort.budget
  rank_cost

include size pieces region ports wide in
theorem all_bill : Power B (Short.viewsFee v w z t k N) (E+148*Q+12000) := by
  power_setup base
  unfold Short.viewsFee Short.assembleFee Short.viewFee Short.setupFee Short.listRate
    Short.evalFee Columns.bill Runs.bill Sort.budget Scatter.fee
  rank_cost

include size wide ports radius names in
theorem packing :
    Power B (Short.namingFee v w t (Short.groupsLimit t R) p p k) (E+119*Q+33*(loss B W/2)) := by
  power_setup base
  have deep : Power B (depth w) 3 := wide.steps (Nat.le_trans (by decide) base.big) base.two
  have tr : Power B (Short.groupsLimit t R) (111*Q+33*(loss B W/2)+17000) := by
    unfold Short.groupsLimit Profiles.length
    scale_cases B W <;> rank_cost
  have pc : Power B (Short.judgeFee w t (Short.groupsLimit t R)) (118*Q+33*(loss B W/2)+24000) := by
    unfold Short.judgeFee Short.mismatchFee Short.checkFee Short.supportFee
      Short.sumFee Short.rankFee Short.evalFee
    scale_cases B W <;> rank_cost
  unfold Short.namingFee Short.sheetFee Short.visitFee Short.query Short.markFee
    Short.strokeFee Short.evalFee perRep
  dsimp only
  scale_cases B W <;> rank_cost

include size pieces region ports radius wide names in
theorem block : Power B (blockPrice v k N w z t R U p) (E+148*Q+2*loss B W+16000) := by
  power_setup base
  have := library_bill base pieces ports wide names
  have := all_bill base size pieces region ports wide
  have := packing base size ports radius wide names
  unfold blockPrice
  scale_cases B W <;> rank_cost

include size pieces region ports radius wide names sites blocks in
theorem global_bound : Power B (globalPrice v k N w z t R U p b m) (E+half-11*Q+3*loss B W+27000) := by
  power_setup base
  have := ranks base size pieces ports
  have := component base pieces region ports
  have := terminal base pieces region ports radius sites
  have := block (U:=U) base size pieces region ports radius wide names
  unfold globalPrice
  scale_cases B W <;> rank_cost

end Diameter.Analysis
