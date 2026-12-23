module

public import Diameter.Machine.Self
public import Diameter.Driver
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-!
# Realizing the basic searches, combinators and comparison sort

Each command produces closed syntax, a bound on the constant
multiplier given that of the arguments, and a universal theorem.
Proofs after the recursion commands pay for one activation.
-/

namespace Diameter.Machine
@[simp] theorem clearBill : emptyBill = 0 := rfl
end Diameter.Machine

realize_program depth

realize_rec bisect by
  intro p a s U
  unfold Safe
  split
  · simp
  simp only
  split <;> simp [reserve] <;> omega

realize_rec Sort.merge by
  intro X p xs ys U
  cases xs
  · simp [Safe]
  cases ys
  · simp [Safe]
  simp [Safe]
  split <;> simp [reserve] <;> omega

realize_rec Sort.sort by
  intro X p n xs U
  cases n
  · exact ⟨rfl, Nat.zero_lt_succ _, Nat.zero_le _, (Nat.mul_zero _).symm⟩
  cases xs
  · simp [Safe]
  rename_i x xs
  cases xs
  · simp [Safe]
  simp [Safe,reserve,Nat.mul_add]
  omega

realize_rec Meter.visit by
  intro X Y f xs U
  cases xs <;> simp [Safe,reserve] <;> omega

realize_rec Meter.gather by
  intro X Y f xs U
  cases xs <;> simp [Safe,reserve] <;> omega

realize_rec Cluster.evaluate by
  intro X f xs U
  cases xs <;> simp [Safe, reserve] <;> omega

realize_rec Meter.highest by
  intro X f xs U
  cases xs with
  | nil => simp [Safe]
  | cons _ ys =>
    cases ys <;> simp [Safe,reserve] <;> omega

realize_program selectLast
realize_program Sort.order
realize_program Meter.lowest
realize_program Meter.read
realize_program Meter.next
