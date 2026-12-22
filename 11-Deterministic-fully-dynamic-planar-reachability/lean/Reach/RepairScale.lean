module
public import Reach.ArbitraryHeight

@[expose] public section

/-! Quantitative transfer of a local hierarchy-edit bound to a
bound on table traffic at width at most thirteen times the radius.
Charge one unit per visit in addition to entry volume. -/
namespace Reach.Tape
open Flux Contours Model Cost Thirds Archive
variable {n h w d c a f visits volume k : Nat} {l : Layout} {bank : Cache}

theorem linear_item (thin : w ≤ 13*radius n) :
    3*itemMax w+5 ≤ 2400000*units n 2 := by
  have t := table_scale thin
  unfold perNode at t
  unfold itemMax; omega

theorem edit_time (thin : w ≤ 13*radius n) (high : l.height+1 ≤ a*scale n 1)
    (bound : edits bank l + k ≤ c*scale n d)
    (fresh : f ≤ mergeCount bank k l)
    (seen : visits ≤ 2*f+1) (cost : volume ≤ f*(3*itemMax w+3)) :
    visits + volume ≤ 1 + (a*c*2400000)*units n (1+d+2) := by
  have s := scale_mul high bound
  have t := units_mul (Nat.le_trans fresh s) (linear_item thin)
  rw [Nat.mul_add f _ 5] at t
  rw [Nat.mul_add f _ 3] at cost
  omega

theorem service_estimate (thin : w ≤ 13*radius n) (high : l.height+1 ≤ a*scale n 1)
    (ed : edits bank l + k ≤ c*scale n d)
    (fresh : f ≤ mergeCount bank k l)
    (seen : visits ≤ 2*f+1) (cost : volume ≤ f*(3*itemMax w+3)) :
    bound n 1 2 (2*(1+a*c*2400000)) (1+d+2) (visits+volume) := by
  let y := 1+d+2
  let C := 1+a*c*2400000
  have pos : 1 ≤ units n y :=
    Nat.mul_pos (Nat.pow_pos (by unfold logScale; omega)) (radius_pos n)
  have le : visits+volume ≤ C*units n y := by
    have q := edit_time thin high ed fresh seen cost
    change visits + volume ≤ 1 + a*c*2400000*units n y at q
    unfold C
    rw [Nat.add_mul,Nat.one_mul]; omega
  exact unit_bound le

end Reach.Tape
