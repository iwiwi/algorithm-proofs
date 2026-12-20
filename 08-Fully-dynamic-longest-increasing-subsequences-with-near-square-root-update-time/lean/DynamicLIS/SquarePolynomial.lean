module

public import DynamicLIS.SquareLoad

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.Dual
open Machine

variable {K : Type} {x y z v p q : Value K} {h g : Heap K} {a c : Code}
  {i j k m n W t u b : Nat} {ed : Edit K} {ws xs ys part : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

open Measured

theorem change_poly (W : Nat) :
    changeCost W = 178 + 11004*logFactor W + 27108*(logFactor W)^2 := by
  unfold changeCost spliceCost windowCost splitCost joinCost rankCost countCost
  grind

theorem make_poly (W : Nat) :
    makeRate W (logFactor W) = 3307 + 29477*logFactor W + 136340*(logFactor W)^2 := by
  unfold makeRate axisRate Flat.accessCost windowCost splitCost joinCost scanRate
    writeCost stitchCost assembleCost glueCost shiftCost scanCost chartCost rankCost countCost
  rw [change_poly]
  grind

theorem pass_poly (W : Nat) :
    passCost W (logFactor W) = 1207 + 25339*logFactor W + 210004*(logFactor W)^2 := by
  unfold passCost differenceCost repairCost finishCost flipCost deltaCost findCost evalCost
    Flat.accessCost windowCost splitCost joinCost glueCost shiftCost chartCost rankCost countCost
  rw [change_poly]
  grind

theorem preparation_poly (b : Nat) :
    preparation b = 126 + (3500 + 29477*depth b + 136340*(depth b)^2)*b +
      (3394 + 29477*depth b + 136340*(depth b)^2)*b*b := by
  unfold preparation initialCost bootCost packCost depth
  rw [make_poly]
  grind

theorem allowance_poly (b : Nat) :
    allowance b = 32860 + 309309*depth b + 1335492*(depth b)^2 +
      (68756 + 828400*depth b + 4240984*(depth b)^2)*b := by
  unfold allowance firstCost secondCost thirdCost frontCost liveCost backupCost editCost
    changeCostAll localCost crossCost bridgeCost forwardCost depth
  simp only [pass_poly,change_poly,make_poly]
  grind

end DynamicLIS.Square.Dual
