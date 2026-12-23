module

public import Diameter.MiddlePowers

@[expose] public section

/-!
# Numeric bounds at the bottom division
-/

namespace Diameter.Analysis

open Planar.QCircuit Carve Opening

abbrev parentBudget := E+10000
abbrev leafBudget := half+11*Q+45000
abbrev lastBudget := E+half-3*Q+85000

variable {B k W n h f i d L z t R N : Nat} {X Y F : Type} {G : Layout X Y}
  {face : Y → F} {g : Layer G} {o : Origin G} {root v : Patch G}
  {y : Supply o.Point k}

variable (b : Base B k) (S : G.Sphere face n h f) (size : MapSize B n h f)
  (data : TermSize B W z t y)
  (num : Power B N (2*sideExp low))

include b

open Tiny.Data in
theorem issuing (region : Power B z (14*Q)) (ports : Power B t (7*Q+5000))
    (rad : Power B R (41*Q)) (num : Power B N (2*sideExp low)) :
    Power B (issueFee N k z t R) (half+11*Q+30000) := by
  power_setup b
  have := logarithms b region (by decide)
  have := logarithms b num (by decide)
  unfold issueFee Names.fee Names.plainCost Names.perRep Runs.bill
    answerFee exceptionFee Scatter.fee leafTypes Profiles.length packedFee Labels.buildFee Labels.fee Sort.budget maximumFee offerFee
  closed_cost

include S size data in
theorem leaf_cost (q : Compact v face n o k) (r : PatchSize B (sideExp low) v) :
    Compact.fee v n h f k (n+h+f+1) + 1 + 5 + (Injection.fee q.vs.n y.v k+4+1)
        ≤ B^parentBudget ∧
    2+Tiny.makePrice z k + (3+q.searchLeafFee z t y.R+q.vs.n) + q.vs.n ≤ B^leafBudget := by
  power_setup b
  have := data.count
  have := data.patch
  have := data.ports
  have := r.region.down q.order
  have := creation b S size r
  have := toward b r
  have := issuing b data.patch data.ports (data.range b) (r.region.down q.order)
  constructor
  · change Power B _ parentBudget
    unfold Injection.fee
    closed_cost
  change Power B _ leafBudget
  unfold Compact.searchLeafFee Tiny.makePrice Tiny.tableCost Seeded.cost Seeded.fee
  have := r.region
  have := capacity b r
  closed_cost

include data in
theorem final_size (q : Power B n (pieceExp low)) (u : Power B h (pieceExp 7)) :
    Power B (gatherFee (B^parentBudget) (B^leafBudget) n h) lastBudget ∧
    Power B (supplyPrice k z n h) lastBudget := by
  power_setup b
  have := data.patch
  constructor
  · unfold gatherFee;closed_cost
  unfold supplyPrice Tiny.makePrice Tiny.tableCost Seeded.cost Seeded.fee
  closed_cost

end Diameter.Analysis
