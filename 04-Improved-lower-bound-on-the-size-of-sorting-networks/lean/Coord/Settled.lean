module

public import Coord.Pool
public import Coord.Ranges.Part0
public import Coord.Ranges.Part140
public import Coord.Ranges.Part300
public import Coord.Ranges.Part480
public import Coord.Ranges.Part690

@[expose] public section

namespace Coordinated
open Polygon SplineCore

private theorem checked_all : Checked 0 994 :=
  (.join (.join portion_0 portion_140) (.join portion_300 (.join portion_480 portion_690)))

/-- The local inequality for two settled wires, for arbitrary positively associated bits. -/
theorem pool_local {p q r : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr1 : p * q ≤ r) (hr2 : r ≤ p) (hr3 : r ≤ q) :
    h p + h q ≤ h r + h (p + q - r) + (p + q - 2 * r) :=
  Pool.ineq_pool_pool (fun i => checked_all i (Nat.zero_le _)) hp0 hp1 hq0 hq1 hr1 hr2 hr3

end Coordinated
