module

public import Diameter.Price.MergeBill

@[expose] public section

/-!
# Local credit, boundary counts and inherited hole costs
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

open Multiple Seeded

variable {X Y : Type} {G : Layout X Y} {n k : Nat} {I : Index X n}
  {u v : Patch G} {w : Y → Int} {x y : X} {c : Int}

open Analysis

variable {B h t l N m r i j : Nat}

open Carve

set_option maxHeartbeats 600000

def pieces (k r : Nat) (u : Patch G) := refineAt r (separator k) k (height k) u

def Partitions (k r : Nat) (u : Patch G) (xs : List (Patch G)) :=
  Divided r (separator k) 0 (height k) u xs

variable {xs : List (Patch G)}
  (b : Space B k) (a : Size B j u) (lo : 12 ≤ i) (lt : i < j)
include b

theorem scale_ok (p : 12 ≤ i) : Scale (scope B i) (separator k) := by
  rw [scope_target]
  exact suitable b.toBase (by omega)

include a

theorem fits : 7*u.p.h+2 < 2^k := by
  have base := b.toBase
  power_setup base
  have h := a.region.lift b.two (show 2*(j*K)+2000 ≤ E+2000 by
    have := a.high
    unfold E Q K; omega)
  apply b.fits (i:=2*E) _ (by decide)
  closed_cost

theorem l_bound : Power B (u.p.holes+height k+1) 5000 := by
  have base := b.toBase
  power_setup base
  have := a.holes.lift b.two (show (33-j)*100 ≤ 4000 by omega)
  have := hole_power base
  closed_cost

include lt

theorem child_size (e : Partitions k (scope B i) u xs) (m : v ∈ xs) :
    Size B i v := by
  obtain ⟨⟨h,p⟩,_,s⟩ := e.target v m
  have jh := a.high
  refine ⟨(Power.exactPow.lift b.two (Nat.le_add_right _ 2000)).down h,
    (limit_power b.toBase i).down (Nat.add_le_add_right p _),?_,by omega⟩
  exact ((a.holes.add (hole_power b.toBase) b.two).lift b.two (by omega)).down s

theorem reserve_bound : Power B (credit (scope B i) (separator k) 0 u) (2*(j*K)+3000) := by
  have base := b.toBase
  power_setup base
  have := separator_rank base
  have := a.region
  have := a.boundary.down (Nat.le_succ _)
  have := scope_side base i
  have := Nat.mul_le_mul_right K (Nat.le_of_lt lt)
  unfold credit mass
  apply Power.lift
  · power_count
  · exact b.two
  unfold K at *
  omega

theorem amount (e : Partitions k (scope B i) u xs) :
    Power B xs.length (patches i j) := by
  have base := b.toBase
  power_setup base
  have := reserve_bound b a lt
  have := hole_power base
  have := Nat.mul_le_mul_right K (Nat.le_of_lt lt)
  have cost : Power B (scope B i+height k * credit (scope B i) (separator k) 0 u)
      (2*(j*K)+4000) := by
    have q : Power B (scope B i) (2*(i*K)) := Power.exactPow
    apply Power.lift
    · power_count
    · exact b.two
    unfold K at *
    omega
  exact (cost.factor (d:=2*(i*K)) b.two e.count).lift b.two (by unfold patches;omega)

omit b a lt in
private theorem overhead (t : Nat) : 20+(max (2*70) 1+1+(t+3000)) ≤ t+4000 := by omega

include lo

theorem divide_bill :
    let z := pieces k (scope B i) u
    Partitions k (scope B i) u z.out ∧ Power B z.work (2*(j*K)+4000) := by
  have base := b.toBase
  have e : 1024*(0+height k) < separator k := by
    unfold separator high low;omega
  have room := fits b a
  obtain ⟨d,w⟩ := refine_spec (scale_ok b lo) room e (Carve.initial room)
  refine ⟨d,Power.down ?_ w⟩
  power_setup base
  have := reserve_bound b a lt
  have := hole_power base
  unfold Carve.rate
  apply Power.lift
  · power_count
  · exact b.two
  exact overhead _

end Diameter.Price
