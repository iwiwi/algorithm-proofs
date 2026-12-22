module

public import RangeMode.AgSlotRecord

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sweep (Pool)
set_option exponentiation.threshold 1024

def graphBill (a : Band.Params) (k : Nat) := graphTime a*a.Z^k

theorem powG (a : Band.Params) {k : Nat} (hk : k≤960) : a.Z^k≤a.G := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<a.M from Nat.pow_pos (by decide))
  rw [a.GQ,a.M_eq,←Nat.pow_add]
  exact Nat.le_trans (a.power (by omega)) (Nat.le_trans a.strong a.BQ)

theorem slotG (a : Band.Params) : slots a≤a.G :=
  Nat.le_trans (slots_Z _) (powG _ (by decide))

theorem powD (a : Band.Params) {k : Nat} (hk : k≤1024) : a.Z^k≤a.d := by
  have hd : a.B≤a.d := Nat.le_trans (Nat.le_mul_of_pos_right _ a.tp)
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos a.wp (Nat.pow_pos a.tp)))
  exact Nat.le_trans (a.power hk) (Nat.le_trans a.strong hd)

theorem powW (a : Band.Params) {k : Nat} (hk : k≤1024) : a.Z^k≤a.W :=
  Nat.le_trans (powerN _ hk) a.NW

theorem pair_budget (a : Band.Params) {k : Nat} (hk : k≤60) :
    pairCount a*a.Z^k≤a.W :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a.g_le)) (a.Garea hk)

theorem G_pair (a : Band.Params) : a.G≤pairCount a := Nat.le_mul_of_pos_right _ a.gp

theorem bill_mono (a : Band.Params) {i j : Nat} (h : i≤j) :
    graphBill a i≤graphBill a j := Nat.mul_le_mul_left _ (a.power h)

theorem bill_shift (a : Band.Params) (j k : Nat) :
    graphBill a j*a.Z^k=graphBill a (j+k) := by
  rw [graphBill,graphBill,Nat.mul_assoc,Nat.pow_add]

theorem bill_ge (a : Band.Params) (k : Nat) : graphTime a≤graphBill a k :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos a.zp)

theorem pair_time (a : Band.Params) {j : Nat} (h : j≤1024) (k : Nat) :
    pairCount a*a.Z^j≤graphBill a k :=
  Nat.le_trans (Nat.mul_le_mul_left _ (powD a h)) (bill_ge a k)

theorem pair_bill (a : Band.Params) (k : Nat) : pairCount a≤graphBill a k :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ a.dp) (bill_ge _ _)

theorem bill_step (a : Band.Params) {j k n t : Nat} (hn : n≤a.Z^j)
    (ht : t≤graphBill a k) : steps n t≤graphBill a (j+(k+1)) :=
  scaledSteps a hn ht (graph_pos a)

theorem bill_pos (a : Band.Params) (k : Nat) : 0<graphBill a k :=
  Nat.lt_of_lt_of_le (graph_pos _) (bill_ge _ _)

theorem nice_time (a : Band.Params) : a.G*niceWork a=graphBill a 9 := by
  unfold niceWork graphBill graphTime pairCount; ac_rfl

theorem greedy_cost {a : Band.Params} {p : Pool} (hg : p.G=a.G) (hp : p.P=a.t^16) :
    greedyWork p≤graphBill a 9 := by
  have hz : p.P+1≤a.Z^3 := by rw [hp]; exact slots_Z _
  have hu : steps p.G (p.P+1)≤a.G*a.Z^4 := scale_by _ (Nat.le_of_eq hg) hz
  have h₀ : greedyTick p (p.P+1)≤pairCount a*a.Z^5 := by
    rw [pairCount,Nat.mul_assoc,Nat.pow_succ a.Z 4,←Nat.mul_assoc a.G (a.Z^4)]
    exact step_le (twoZ a) (Nat.le_of_eq hg) hu (Nat.mul_pos a.gp (Nat.pow_pos a.zp))
  apply Nat.le_trans (Nat.mul_le_mul hz h₀)
  rw [Nat.mul_left_comm,←Nat.pow_add]
  exact pair_time _ (by decide) _

end RangeMode.AG
