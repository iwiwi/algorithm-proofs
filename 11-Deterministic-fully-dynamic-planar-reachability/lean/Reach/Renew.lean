module
public import Reach.AtlasIndex

@[expose] public section

/-! A prefix bound including every cold rebuild. Composition is
against the sum of the local change parameters and does not hide
an additive rebuild per update. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports Model
variable {n k i t : Nat} {X Y Z : Graph n} {a : Atlas X} {b : Atlas Y} {c : Atlas Z}

def coldRate := 6*(price*4^3*6)
def chargeRate := perPort + 3*coldRate
def deposit (n : Nat) := coldRate * units n 5
def priceMark (n : Nat) := chargeRate * units n 5

theorem radii (n : Nat) : n+2 ≤ radius n * radius (6*n) := by
  apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
  rw [Nat.mul_pow,Nat.pow_two (n+2)]
  exact Nat.mul_le_mul (square n).1 (Nat.le_trans (by omega) (square (6*n)).1)

theorem cold_linear {x : Index a} (h : x.Rebuilt t) : bound n 1 1 coldRate 3 t := by
  have z := x.memory
  rw [bound,Nat.pow_one,Nat.pow_one,Nat.pow_one] at z ⊢
  rw [coldRate,Nat.mul_assoc 6,Nat.mul_assoc 6]
  exact Nat.le_trans h.2.1 (Nat.mul_le_mul_left _ z)

theorem cold_paid {x : Index a} (h : x.Rebuilt t) :
    t ≤ radius (6*n) * deposit n := by
  have z := cold_linear h
  rw [bound,Nat.pow_one,Nat.pow_one,Nat.pow_one] at z
  have l := Nat.pow_le_pow_right (n:=logScale n) (by unfold logScale; omega)
    (by decide : 3 ≤ 5)
  apply Nat.le_trans z
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ l) (radii n))
  unfold deposit units scale
  exact Nat.le_of_eq (by ac_rfl)

theorem hot_paid (u : bound n 1 2 (k*perPort) 5 t) :
    t + 3*k*deposit n ≤ k*priceMark n := by
  have q : t ≤ (k*perPort)*units n 5 := by
    apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
    rw [bound,Nat.pow_one] at u
    rw [units,scale,← Nat.mul_assoc,Nat.mul_pow]
    exact Nat.le_trans u (Nat.mul_le_mul_left _ (square _).1)
  apply Nat.le_trans (Nat.add_le_add_right q _)
  unfold priceMark deposit chargeRate
  rw [Nat.add_mul,Nat.mul_add k]
  exact Nat.le_of_eq (by ac_rfl)

def rebuildOrUpdate (x : Index a) (y : Index b) (k t : Nat) :=
  x.Shift y k t ∨ (radius (6*n) < x.age+3*k ∧ y.Rebuilt t)

theorem per_edit (pos : 0 < n) (x : Index a) (l : deltaCost a b k) :
    ∃ y : Index b, ∃ t, rebuildOrUpdate x y k t ∧
      t + y.age*deposit n ≤ x.age*deposit n + k*priceMark n := by
  by_cases r : x.age+3*k ≤ radius (6*n)
  · obtain ⟨y,t,r,c⟩ := x.update l r
    have e := Nat.mul_le_mul_right (deposit n) r.2.1
    rw [Nat.add_mul] at e
    have := hot_paid c
    exact ⟨_,_,.inl r,by omega⟩
  obtain ⟨y,t,u⟩ := Index.construct pos b
  refine ⟨_,_,.inr ⟨Nat.lt_of_not_ge r,u⟩,?_⟩
  have h := Nat.le_trans (cold_paid u) (Nat.mul_le_mul_right _ (Nat.le_of_not_ge r))
  rw [Nat.add_mul] at h
  have z := hot_paid (k:=k) (n:=n) (t:=0) (Nat.zero_le _)
  rw [u.1,Nat.zero_mul]; omega

end Reach.Pairs
