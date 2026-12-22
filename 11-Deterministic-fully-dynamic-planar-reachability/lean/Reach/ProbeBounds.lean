module
public import Reach.ProbeMeter

@[expose] public section

/-! Explicit powers of logScale for space, initialization and per-operation cell probes. -/
namespace Reach.Snapshot
open Probe Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

def coeff := 16777216

def budget (n : Nat) := coeff * (logScale n)^3 * (n+2)

theorem time_small (n : Nat) : State.time n ≤ 5000000*growth n 3 := by
  have t : 51+18*(tall n+1) ≤ 141*logScale n := by
    have p := depth_log n; unfold logScale at *; omega
  have b := times_growth t (stride_small n)
  have c : 0 < growth n 3 :=
    Nat.mul_pos (Nat.pow_pos (by unfold logScale; omega)) (radius_pos _)
  change _ ≤ 4371000*growth n 3 at b
  unfold State.time
  omega

theorem time_bound (n : Nat) : bound n 1 2 coeff 3 (State.time n) := by
  have h := Nat.pow_le_pow_left (time_small n) 2
  unfold bound; rw [Nat.pow_one]
  apply Nat.le_trans h
  rw [growth,←Nat.mul_assoc,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (square n).2)
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.mul_assoc,Nat.mul_right_comm _ _ 4]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem space_small (n : Nat) : space n ≤ 2852000*((logScale n)^2*(n+2)) := by
  rw [space,places_length]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (stride_small n)) ?_
  have e : 23 * radius n * (31000 * growth n 2) =
      713000 * (logScale n)^2 * radius n ^ 2 := by
    unfold growth; rw [show 713000 = 23*31000 from rfl,Nat.pow_two (radius n)]; ac_rfl
  rw [e]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (square n).2)
  rw [show 2852000 = 713000 * 4 from rfl]
  exact Nat.le_of_eq (by ac_rfl)

theorem input_bound (n : Nat) : 5+2*(7*n) + space n ≤ budget n := by
  have h := space_small n
  have p : 0 < logScale n := Nat.succ_pos _
  have g : n+2 ≤ (logScale n)^2*(n+2) :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos p)
  have l := Nat.mul_le_mul_right (n+2) (Nat.pow_le_pow_right p (show 2 ≤ 3 by decide))
  unfold budget coeff; rw [Nat.mul_assoc]
  omega

theorem alphabet (n : Nat) : budget n ≤ 2^(coeff*logScale n) := by
  have h : logScale n ≤ 2^logScale n := Nat.le_of_lt Nat.lt_two_pow_self
  have m : n+2 ≤ 2^logScale n := Nat.le_of_lt Nat.lt_log2_self
  refine Nat.le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul (show coeff ≤ 2^24 by decide) (Nat.pow_le_pow_left h 3)) m) ?_
  rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold coeff logScale; omega

theorem init_size {x : Nat} (h : x ≤ budget n) : bound n 1 1 coeff 3 x := by
  simpa only [bound,Nat.pow_one,budget] using h

theorem raw_size (m : L.Nodup) (a : planar (inputGraph L)) : L.length ≤ 7*n := by
  have w : Lists (active (inputGraph L)) L := ⟨m,fun z => by cases z; exact Iff.rfl⟩
  rw [←w.size_eq]
  exact Nat.le_trans (size_mono (fun _ h => .inr h)) (base_size a)

end Reach.Snapshot
