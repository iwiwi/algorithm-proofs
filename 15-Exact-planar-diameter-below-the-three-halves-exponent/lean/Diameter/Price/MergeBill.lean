module

public import Diameter.Price.ZoneData
public import Diameter.TargetSequence

@[expose] public section

/-!
# An exponent ledger for computing prices
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

open Multiple Seeded

variable {X Y : Type} {G : Layout X Y} {n k : Nat} {I : Index X n}
  {u v : Patch G} {w : Y → Int} {x y : X} {c : Int}

open Analysis

variable {B h t l N m r i j : Nat}

abbrev K : Nat := 419430400

def patches (i j : Nat) := 2*(j*K)-2*(i*K)+5000
def request (i : Nat) := 2*(i*K)+31*K+i*100000

def limits (k r : Nat) := separator k * Layout.side r + 1

def scope (B i : Nat) := B^(2*(i*K))

structure Size (B i : Nat) (u : Patch G) : Prop where
  region : Power B u.p.h (2*(i*K)+2000)
  boundary : Power B (u.p.marks+1) (i*K+2000)
  holes : Power B u.p.holes ((33-i)*100)
  high : i ≤ 32

variable (b : Base B k)
include b

omit b in
theorem scope_target (i : Nat) : scope B i = target B (i*100) := by
  unfold target scope sizeExp
  rw [Nat.mul_assoc i];rfl

theorem scope_side (i : Nat) : Power B (Layout.side (scope B i)) (i*K+1) := by
  rw [scope_target]
  simpa only [Nat.mul_assoc,K,Q,Nat.reduceMul] using side b (i*100)

theorem limit_power (i : Nat) : Power B (limits k (scope B i)) (i*K+2000) := by
  have := scope_side b i
  have := separator_rank b
  power_setup b
  unfold limits
  rank_cost

theorem hole_power : Power B (Carve.height k) 20 := by
  power_setup b
  unfold Carve.height Carve.block
  closed_cost

theorem bottom_bill (a : Size B 12 u) :
    Power B (bottomFee k u.p.n u.p.h) (request 12) := by
  power_setup b
  have := a.region
  have := a.region.down u.p.vertices
  unfold bottomFee plainFee loopFee minFee request
  closed_cost

set_option maxHeartbeats 800000 in
theorem child_bill (a : Size B i u) (hi : i ≤ 28) :
    Power B (dataFee k u.p.n u.p.h (u.p.marks+1) u.p.holes)
      (2*(i*K)+28*K+20000) := by
  power_setup b
  have := a.region
  have := a.region.down u.p.vertices
  have := a.boundary
  have := a.holes.lift b.two (show (33-i)*100 ≤ 5000 by omega)
  have := Nat.mul_le_mul_right K hi
  unfold dataFee redFee rimFee columnFee keyFee putFee Seeded.cost Seeded.fee
  variable_cost

set_option maxHeartbeats 4000000 in
theorem plain_bill (pos : 12 ≤ i) (lt : i < j) (bound : 2*j ≤ 31+i)
    (size : Power B r (2*(i*K))) (ports : Power B t (i*K+2000))
    (many : Power B N (patches i j)) :
    Power B (ordinaryFee k r t N) (2*(j*K)+31*K+40000) := by
  power_setup b
  have := Nat.mul_le_mul_right K bound
  have := Nat.mul_le_mul_right K lt
  have := Nat.mul_le_mul_right K pos
  unfold patches at many
  unfold K at *
  unfold ordinaryFee loopFee minFee liftFee gatherFee pairFee Zone.writeFee
    Zone.bidFee Zone.getFee putFee
  variable_cost

theorem prep_bill (pieces : Power B m (22*K+3000)) (holes : Power B l 5000) :
    Power B (zoneBuild k (B^(6*K)) m l) (62*K+16000) := by
  power_setup b
  unfold zoneBuild setupFee diffFee keyFee putFee Zone.getFee
  closed_cost

theorem query_bill (pieces : Power B m (22*K+3000)) (holes : Power B l 5000) :
    Power B (zoneUse k (B^(6*K)) m l) (50*K+16000) := by
  power_setup b
  unfold zoneUse useFee cellFee pairFee singleFee testFee Zone.bidFee Zone.getFee
  closed_cost

theorem top_bill (size : Power B r (2*(28*K))) (ports : Power B t (28*K+2000))
    (many : Power B N (patches 28 32)) (holes : Power B l 5000) :
    Power B (rapidFee k r t l (B^(6*K)) N) (94*K+50000) := by
  power_setup b
  have pieces : Power B (count t (B^(6*K))) (22*K+3000) := by
    unfold count
    closed_cost
  have := prep_bill b pieces holes
  have := query_bill b pieces holes
  unfold rapidFee
  dsimp only
  unfold setupFee loopFee minFee useFee liftFee gatherFee Zone.writeFee Zone.bidFee Zone.getFee
    putFee
  closed_cost

end Diameter.Price
