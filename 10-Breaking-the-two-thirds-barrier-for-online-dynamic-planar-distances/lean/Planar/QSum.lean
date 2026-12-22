module
public import Planar.QBins

@[expose] public section

namespace Planar.QOrder
open Planar.QCircuit Planar.Credit
open scoped Classical

variable {V U : Type} {xs : List V} {p q : V → Int} {F G : V → V → Int}

theorem sum_ext (h : ∀ x ∈ xs, p x = q x) : add xs p = add xs q := by
  have t := add_zero xs (fun x => p x - q x) (fun x m => by simp [h x m])
  rw [add_sub] at t
  omega

theorem sum_le (h : ∀ x ∈ xs, p x ≤ q x) : add xs p ≤ add xs q := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    rw [cons,cons]
    exact Int.add_le_add (h _ (List.mem_cons_self ..))
      (ih (fun _ m => h _ (List.mem_cons_of_mem x m)))

theorem sum_nonneg (h : ∀ x ∈ xs, 0 ≤ p x) : 0 ≤ add xs p := by
  have k := sum_le (p:=fun _ => 0) h
  rwa [add_zero xs _ (fun _ _ => rfl)] at k

theorem sum_const (xs : List V) (a : Int) : add xs (fun _ => a) = (xs.length:Int)*a := by
  induction xs with
  | nil => simp [add]
  | cons x xs ih =>
    rw [cons,ih,List.length_cons,Int.natCast_add,Int.add_mul]; simp [Int.add_comm]

theorem sum_nat (xs : List V) (w : V → Nat) : add xs (fun x => (w x:Int)) = total w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [cons,ih,total,Int.natCast_add]

theorem sum_left (xs : List V) (a : Int) (p : V → Int) :
    add xs (fun x => a * p x) = a * add xs p := by
  induction xs with
  | nil => simp [add]
  | cons x xs ih => rw [cons,ih,cons,Int.mul_add]

theorem sum_right (xs : List V) (p : V → Int) (a : Int) :
    add xs (fun x => p x * a) = add xs p * a := by
  simp only [Int.mul_comm _ a, sum_left]

theorem sum_pair (xs : List V) (ys : List U) (p : V → U → Int) :
    add xs (fun x => add ys (p x)) = add ys (fun y => add xs (fun x => p x y)) := by
  induction xs with
  | nil => exact (add_zero _ _ (fun _ _ => rfl)).symm
  | cons x xs ih => simp only [cons,ih,add_plus]

noncomputable def part (xs : List V) (P : V → Prop) :=
  xs.filter (fun x => decide (P x))

def opp (P : V → Prop) (x : V) := ¬P x

theorem mem_part {P : V → Prop} {x : V} : x ∈ part xs P ↔ x ∈ xs ∧ P x := by simp [part]

theorem part_sub (P : V → Prop) : part xs P ⊆ xs := fun _ h => (mem_part.mp h).1

theorem sum_part (xs : List V) (P : V → Prop) (p : V → Int) :
    add (part xs P) p = add xs (fun x => if P x then p x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold part at *
    by_cases h : P x <;> simp [h,cons,ih]

theorem part_len (xs : List V) (P : V → Prop) :
    (part xs P).length + (part xs (opp P)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold part opp at *; simp only [decide_not] at ih
    by_cases h : P x <;> simp [h] <;> omega

end Planar.QOrder
