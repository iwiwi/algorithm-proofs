module

public import Diameter.Machine.PriceProjection
public import Diameter.Signed.Compare
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-! Shared primitives and the direct fallback. -/

realize_program Price.cheap
realize_program_with Signed.slowPrice by pay_pass
realize_program Signed.normalize
realize_program Signed.trim
realize_program Signed.slow
namespace Diameter.Signed
open Price Analysis
variable {Y F : Type} {n h f k B W M : Nat} {A : Layout (Fin n) Y} {face : Y → F}
  {w : Y → Int} (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y) (env : Original B k W n h)

def continueWith (a : Nat → Meter (Array Int)) (r : Array Int → Meter (Int × List Int)) :=
  (a 0).next r

def explicitSmall (d : Y) (w : Y → Int) (W : Nat) :=
  continueWith (fun _ => slowPrice A S.vertices S.darts w) (slow S d w W)

theorem direct_eq (d : Y) (w : Y → Int) (W : Nat) :
    explicitSmall S d w W = smallCase S d w W := rfl

realize_program continueWith
realize_program explicitSmall
realize_as smallCase by explicitSmall using direct_eq
end Diameter.Signed
