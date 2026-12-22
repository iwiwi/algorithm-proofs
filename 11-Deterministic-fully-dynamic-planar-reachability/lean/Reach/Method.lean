module
public import Reach.Renew

@[expose] public section

/-! An online method in the table model. The next drawings are
provided with each update. The choice functions are fixed before
the sequence begins and need no information about later operations. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports Model
variable {n k i t : Nat} {X Y Z : Graph n} {a : Atlas X} {b : Atlas Y} {c : Atlas Z}

structure Method (n : Nat) where
  first : ∀ {X : Graph n} (a : Atlas X), Index a × Nat
  load : ∀ {X : Graph n} (a : Atlas X), (first a).1.Rebuilt (first a).2
  move : ∀ {X Y : Graph n} {a : Atlas X} {b : Atlas Y} {k},
    Index a → deltaCost a b k → Index b × Nat
  step : ∀ {X Y : Graph n} {a : Atlas X} {b : Atlas Y} {k}
    (x : Index a) (l : deltaCost a b k),
    let y := move x l
    rebuildOrUpdate x y.1 k y.2 ∧ y.2 + y.1.age*deposit n ≤ x.age*deposit n + k*priceMark n

noncomputable def method (pos : 0 < n) : Method n :=
  { first := fun a => ⟨(Index.construct pos a).choose,
      (Index.construct pos a).choose_spec.choose⟩
    load := fun a => (Index.construct pos a).choose_spec.choose_spec
    move := fun x l => ⟨(per_edit pos x l).choose,(per_edit pos x l).choose_spec.choose⟩
    step := fun x l => (per_edit pos x l).choose_spec.choose_spec }

def operationRate := chargeRate + lookupCost

theorem normal (h : bound n 1 2 k 4 t) : t ≤ k*units n 5 := by
  have q : t ≤ k*units n 4 := by
    apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
    rw [bound,Nat.pow_one] at h
    rw [units,scale,← Nat.mul_assoc,Nat.mul_pow]
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (square _).1)
  exact Nat.le_trans q (Nat.mul_le_mul_left _ (units_up n 4))

def charge (n : Nat) := operationRate * units n 5

inductive Prefix (m : Method n) : {X : Graph n} → {a : Atlas X} →
    Index a → Nat → Nat → Prop where
  | empty {X : Graph n} {a : Atlas X} (x : Index a) : Prefix m x 0 0
  | query {X : Graph n} {a : Atlas X} {x : Index a} (u v) {marks time} :
      Prefix m x marks time →
      Prefix m x (marks+1) (time+(x.directory.ask u v).2)
  | edit {X Y : Graph n} {a : Atlas X} {b : Atlas Y} {x : Index a} {k}
      (l : deltaCost a b k) {marks time} :
      Prefix m (m.move x l).1 marks time →
      Prefix m x (marks+k) (time+(m.move x l).2)

theorem Prefix.pay {m : Method n} {x : Index a} (h : Prefix m x k t) :
    t ≤ x.age*deposit n + k*charge n := by
  have z : charge n = priceMark n + lookupCost*units n 5 := by
    rw [charge,operationRate,Nat.add_mul,priceMark]
  induction h with
  | empty => exact Nat.zero_le _
  | @query X a x u v k t _ ih =>
    have := normal (x.answer u v).2.1
    rw [Nat.succ_mul]; omega
  | @edit X Y a b x k l j u _ ih =>
    have q := (m.step x l).2
    have w := Nat.mul_le_mul_left k (show priceMark n ≤ charge n by omega)
    rw [Nat.add_mul]; omega

theorem Index.peak (x : Index a) (y : Index b) :
    bound n 1 1 (2*(price*4^3*6)) 3 (x.bytes+y.bytes) := by
  have u := x.memory
  have v := y.memory
  simp only [bound,Nat.pow_one] at *
  rw [Nat.mul_assoc 2, Nat.mul_assoc 2]
  omega

theorem Method.cost (m : Method n) (a : Atlas X) :
    bound n 1 1 coldRate 3 (m.first a).2 ∧
    ∀ k t, Prefix m (m.first a).1 k t → bound n 1 2 (2*(k*operationRate)) 5 t := by
  refine ⟨cold_linear (m.load _),?_⟩
  intro k t h
  have b := h.pay
  rw [(m.load a).1,Nat.zero_mul,Nat.zero_add,charge,← Nat.mul_assoc] at b
  exact unit_bound b

end Reach.Pairs
