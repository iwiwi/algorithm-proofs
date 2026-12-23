module

public import Diameter.Rotation.Credit

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

/-! A combinatorial part of the planar argument. The geometry supplies a
    circular interval for each per-edge usage predicate. The grouping and
    exception count below do not assume anything about the choice of gaps. -/
namespace Planar.Credit
variable {α β : Type}

theorem total_add (xs : List α) (f g : α → Nat) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [total, ih]; omega

theorem total_le (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    refine Nat.add_le_add (h a (by simp)) (ih ?_)
    exact fun x hx => h x (by simp [hx])

theorem total_scale (xs : List α) (c : Nat) (f : α → Nat) :
    total (fun x => c * f x) xs = c * total f xs := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [total, ih, Nat.mul_add]

theorem total_const (xs : List α) (c : Nat) :
    total (fun _ => c) xs = c * xs.length := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp [total, ih, Nat.mul_add, Nat.add_comm]

end Planar.Credit
