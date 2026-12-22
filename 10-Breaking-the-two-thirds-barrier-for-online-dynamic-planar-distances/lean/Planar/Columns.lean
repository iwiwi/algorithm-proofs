module
public import Planar.Cuts

@[expose] public section
namespace Planar.Columns
open Planar.Credit
variable {R C K : Type}

theorem sum_swap (a : List R) (b : List C) (f : R → C → Nat) :
    total (fun i => total (f i) b) a =
      total (fun j => total (fun i => f i j) a) b := by
  induction a with
  | nil =>
    change 0 = total (fun _ => 0) b
    simp [total_const]
  | cons x xs ih =>
    simp only [total, total_add, ih]

theorem one_if_distinct (xs : List R) (p : R → Bool)
    (unique : xs.Pairwise (fun x y => ¬(p x = true ∧ p y = true))) :
    total (fun x => (p x).toNat) xs ≤ 1 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp unique
    cases h : p x with
    | false => simpa [total, h] using ih rest
    | true =>
      have none : total (fun pnt => (p pnt).toNat) xs ≤ total (fun _ => 0) xs := by
        apply total_le
        intro v hv
        have ht := head v hv
        cases hvp : p v
        · simp
        · exact False.elim (ht ⟨h,hvp⟩)
      rw [total_const] at none
      simp [total,h,Nat.eq_zero_of_le_zero (by simpa using none :
        total (fun pnt => (p pnt).toNat) xs ≤ 0)]
theorem subset_weight [DecidableEq C] (xs ys : List C) (f : C → Nat)
    (distinct : xs.Pairwise (fun i j => i ≠ j)) (inc : ∀ x ∈ xs, x ∈ ys) :
    total f xs ≤ total f ys := by
  let g (x y : C) := f y * (decide (x = y)).toNat
  have step : total f xs ≤ total (fun i => total (g i) ys) xs := by
    apply total_le
    intro x hx
    have mem := inc x hx
    clear inc
    induction ys with
    | nil => contradiction
    | cons j js ih =>
      rcases List.mem_cons.mp mem with eq | h
      · simp [total, g, eq]
      · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
  apply Nat.le_trans step
  rw [sum_swap xs ys g]
  apply total_le
  intro k _
  have once : total (fun i => (decide (i = k)).toNat) xs ≤ 1 := by
    apply one_if_distinct xs (fun x => decide (x = k))
    apply List.Pairwise.imp_of_mem _ distinct
    intro a b _ _ diff h
    simp at h
    exact diff (h.1.trans h.2.symm)
  unfold g
  rw [total_scale]
  exact Nat.le_trans (Nat.mul_le_mul_left _ once) (Nat.le_of_eq (Nat.mul_one _))

end Planar.Columns
