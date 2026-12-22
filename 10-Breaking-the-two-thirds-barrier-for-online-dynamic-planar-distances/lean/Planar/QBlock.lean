module
public import Planar.QSum

@[expose] public section

namespace Planar.QOrder
open Planar.QCircuit
open scoped Classical

variable {V : Type} {xs ys : List V} {P : V → Prop} {a b : V → Nat} {r s : Nat}

def bucket (a : V → Nat) (r : Nat) (x : V) := a x / 2^r

def Block (xs : List V) (a : V → Nat) (r : Nat) :=
  ∀ x ∈ xs, ∀ y ∈ xs, bucket a r x = bucket a r y

def low (a : V → Nat) (r : Nat) (x : V) := bucket a r x % 2 = 0

def Half (Q : V → Prop) (a : V → Nat) (r : Nat) :=
  Q = low a r ∨ Q = opp (low a r)

theorem bucket_up (a : V → Nat) (r : Nat) (x : V) :
    bucket a (r+1) x = bucket a r x / 2 := by
  simp only [bucket,Nat.pow_succ,Nat.div_div_eq_div_mul]

theorem bucket_mono {x y : V} (le : s ≤ r) (eq : bucket a s x = bucket a s y) :
    bucket a r x = bucket a r y := by
  induction le with
  | refl => exact eq
  | step _ ih => rw [bucket_up,bucket_up,ih]

theorem Block.small {m : Nat} (bound : ∀ x ∈ xs, a x < m) (power : m ≤ 2^r) :
    Block xs a r := by
  intro x p y q
  exact (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (bound x p) power)).trans
    (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (bound y q) power)).symm

theorem Block.sub (d : Block xs a r) (e : ys ⊆ xs) : Block ys a r :=
  fun _ p _ q => d _ (e p) _ (e q)

theorem Block.half (d : Block xs a (r+1)) {Q : V → Prop} (h : Half Q a r) :
    Block (part xs Q) a r := by
  intro x p y q
  obtain ⟨px,hx⟩ := mem_part.mp p
  obtain ⟨py,hy⟩ := mem_part.mp q
  have k := d _ px _ py
  rw [bucket_up,bucket_up] at k
  rcases h with rfl|rfl
  · unfold low at hx hy
    omega
  · unfold opp low at hx hy
    omega

theorem Block.before (d : Block xs a (r+1)) {x y : V}
    (p : x ∈ part xs (low a r)) (q : y ∈ part xs (opp (low a r))) : a x < a y := by
  obtain ⟨px,hx⟩ := mem_part.mp p
  obtain ⟨py,hy⟩ := mem_part.mp q
  have k := d _ px _ py
  rw [bucket_up,bucket_up] at k
  unfold opp low at hy
  unfold low at hx
  apply Nat.lt_of_not_ge
  intro le
  have m : bucket a r y ≤ bucket a r x := Nat.div_le_div_right le
  omega

end Planar.QOrder
