module

@[expose] public section

/-!
# A lower bound on sorting network size

The list of gates is fixed before the input is chosen. The two outputs
of a gate are its minimum and maximum. We allow either orientation and
even an identity gate charged at unit cost. Hence the theorem applies
in particular when the minimum must go to the lower numbered wire.

We only require sorting Boolean vectors. Every sorter for arbitrary
ordered keys meets this requirement. A comparison of unequal bits
counts once, regardless of whether those bits change wires. The second
theorem produces one input for the whole network.

This statement file has no project imports. The accompanying proof
extends the deferred-output approach of Anton Totomanov (2026).
-/

namespace ButterflyBarrierLB

/-- The two designated output wires, in order of value. -/
structure CE (n : Nat) where
  lo : Fin n
  hi : Fin n
  deriving DecidableEq, Repr

/-- A comparator network on n wires. Its size is its list length. -/
abbrev Net (n : Nat) := List (CE n)

/-- An AND on the minimum wire and an OR on the maximum wire.
All other wires are unchanged. Equal indices give the identity. -/
def CE.applyBool {n : Nat} (c : CE n) (v : Fin n → Bool) : Fin n → Bool :=
  fun w =>
    if w = c.lo then (v c.lo && v c.hi)
    else if w = c.hi then (v c.lo || v c.hi)
    else v w

/-- Execute the list from head to tail. -/
def applyNet {n : Nat} : Net n → (Fin n → Bool) → (Fin n → Bool)
  | [], v => v
  | c :: cs, v => applyNet cs (c.applyBool v)

/-- Every bit at or after a one is a one. -/
def IsSorted {n : Nat} (v : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i.val ≤ j.val → v i = true → v j = true

/-- All binary inputs are sorted into nondecreasing order. -/
def Sorts (n : Nat) (net : Net n) : Prop :=
  ∀ v : Fin n → Bool, IsSorted (applyNet net v)

/-- Number of gates whose two entering bits differ in this run. -/
def collisions {n : Nat} : Net n → (Fin n → Bool) → Nat
  | [], _ => 0
  | c :: cs, v => (if v c.lo ≠ v c.hi then 1 else 0) + collisions cs (c.applyBool v)

end ButterflyBarrierLB

namespace Coordinated
open ButterflyBarrierLB

/-- Every sorter has at least 1.4225 n log₂ n − O(n) gates.
Here 569/400 = 1.4225. The constant C is independent of n and net.
For positive n we may take m to be the floor of the binary logarithm.
Rounding down loses less than 1.4225 n in the size inequality. -/
theorem lower_bound :
    ∃ C : Nat, ∀ n m : Nat, 2 ^ m ≤ n → ∀ net : Net n, Sorts n net →
      569 * m * n ≤ 400 * net.length + C * n := by
  sorry

/-- At all sufficiently large widths, every sorter admits an input
on which at least 569 n / 400 gates compare unequal bits. -/
theorem many_disagreements :
    ∃ n0 : Nat, ∀ n : Nat, n0 ≤ n → ∀ net : Net n, Sorts n net →
      ∃ x : Fin n → Bool, 569 * n ≤ 400 * collisions net x := by
  sorry

end Coordinated
