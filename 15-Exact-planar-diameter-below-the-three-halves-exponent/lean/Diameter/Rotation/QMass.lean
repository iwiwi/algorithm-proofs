module

public import Diameter.Rotation.QZone
public import Diameter.Rotation.Cuts

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit
open Planar.Credit
open scoped Classical
variable {V D : Type} {n h : Nat}

theorem total_swap (xs : List V) (ys : List D) (p : V → D → Nat) :
    total (fun x => total (p x) ys) xs = total (fun y => total (fun x => p x y) xs) ys := by
  induction xs with
  | nil => simp [total,total_const]
  | cons x xs ih => simp only [total,ih,total_add]

theorem total_perm {xs ys : List V} (eq : xs.Perm ys) (p : V → Nat) :
    total p xs = total p ys := by
  induction eq with
  | nil => rfl
  | cons _ _ ih => rw [total,total,ih]
  | swap => rw [total,total,total,total]; omega
  | trans _ _ u v => exact u.trans v

theorem total_map (xs : List V) (f : V → D) (w : D → Nat) :
    total w (xs.map f) = total (fun x => w (f x)) xs := by
  induction xs <;> simp [total, *]

theorem total_zero (xs : List V) (w : V → Nat) (no : ∀ x ∈ xs, w x = 0) : total w xs = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have t := total_le xs w (fun _ => 0) (fun x h => Nat.le_of_eq (no x h))
  simpa [total_const] using t

theorem total_congr (xs : List V) (w v : V → Nat) (same : ∀ x ∈ xs, w x = v x) :
    total w xs = total v xs :=
  Nat.le_antisymm (total_le _ _ _ (fun x m => Nat.le_of_eq (same x m)))
    (total_le _ _ _ (fun x m => Nat.le_of_eq (same x m).symm))

theorem total_bound (xs : List V) {w : V → Nat} {c : Nat} (small : ∀ x ∈ xs, w x ≤ c) :
    total w xs ≤ c*xs.length := by
  rw [←total_const]
  exact total_le _ _ _ small

theorem total_filter (xs : List V) (w : V → Nat) (P : V → Prop) :
    total w (xs.filter (fun x => decide (P x))) =
    total (fun x => if P x then w x else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x <;> simp [h,total,ih]

theorem total_pick (xs : List V) (u : xs.Nodup) (w : V → Nat) {P : V → Prop}
    (single : ∀ x y, P x → P y → x = y) (hi : ∀ x, P x → w x ≤ h) :
    total (fun x => if P x then w x else 0) xs ≤ h := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨notin,nodup⟩ := List.nodup_cons.mp u
    rw [total]
    by_cases p : P x
    · have no : ∀ y ∈ xs, (if P y then w y else 0) = 0 := by
        intro y m
        apply ite_eq_right
        exact fun q => notin ((single y x q p) ▸ m)
      rw [ite_eq_left p,total_zero xs _ no,Nat.add_zero]
      exact hi x p
    · rw [ite_eq_right p,Nat.zero_add]
      exact ih nodup

namespace Index

variable (I : Index V n) (w : V → Nat) {P Q R : V → Prop}

noncomputable def select (P : V → Prop) := I.list.filter (fun x => decide (P x))

noncomputable def mass (P : V → Prop) := total (fun x => if P x then w x else 0) I.list

noncomputable def count (P : V → Prop) := I.mass (fun _ => 1) P

def weight := total w I.list

theorem mem (P : V → Prop) (x : V) : x ∈ I.select P ↔ P x := by simp [select,I.all]

theorem distinct (P : V → Prop) : (I.select P).Nodup := I.unique.filter _

theorem len (P : V → Prop) : (I.select P).length = I.count P := by
  unfold count mass
  rw [←total_filter,total_const,Nat.one_mul]
  rfl

theorem sub (P : V → Prop) : I.mass w P ≤ I.weight w := by
  apply total_le
  intro x _
  split <;> omega

theorem all_mass : I.mass w (fun _ => True) = I.weight w := by simp [mass,weight]

theorem split_mass (P : V → Prop) :
    I.mass w P + I.mass w (Layout.Neg P) = I.weight w := by
  unfold mass weight
  rw [←total_add]
  apply total_congr
  intro x _
  by_cases h : P x <;> simp [Layout.Neg,h]

theorem mono (le : ∀ x, P x → Q x) : I.mass w P ≤ I.mass w Q := by
  apply total_le
  intro x _
  by_cases h : P x
  · simp [h,le _ h]
  · simp [h]

theorem join (le : ∀ x, P x → Q x ∨ R x) :
    I.mass w P ≤ I.mass w Q + I.mass w R := by
  unfold mass
  rw [←total_add]
  apply total_le
  intro x _
  by_cases h : P x
  · rcases le x h with p|p <;> simp only [h,p,↓reduceIte] <;> omega
  · simp [h]

theorem many (le : ∀ x, P x → Q x ∨ R x) :
    I.count P ≤ I.count Q + I.count R := I.join _ le

theorem zero (no : ∀ x, ¬ P x) : I.mass w P = 0 :=
  total_zero _ _ (fun x _ => ite_eq_right (no x))

theorem nonempty (pos : 0 < I.mass w P) : ∃ x, P x :=
  Classical.byContradiction (fun no =>
    Nat.ne_of_lt pos (I.zero w (fun x h => no ⟨x,h⟩)).symm)

theorem one (x : V) : I.mass w (fun y => y = x) = w x := by
  apply Nat.le_antisymm
  · exact total_pick I.list I.unique _ (fun _ _ a b => a.trans b.symm)
      (fun _ eq => eq ▸ Nat.le_refl _)
  · have := dominates (fun y => if y = x then w y else 0) (I.all x)
    simpa [mass] using this

theorem single (x : V) : I.count (fun y => y = x) = 1 := I.one _ x

theorem cover {ys : List V} (ok : ∀ x, P x → x ∈ ys) : I.count P ≤ ys.length := by
  rw [←I.len]
  exact le_subset (I.distinct _) (fun {x} h => ok x ((I.mem _ _).mp h))

theorem bound (P : V → Prop) : I.count P ≤ n := by
  simpa only [I.length] using I.cover (P:=P) (ys:=I.list) (fun _ _ => I.all _)

theorem bij (p : V → Prop) {g : V → V} (one : ∀ x y, g x = g y → x = y) :
    I.count (fun x => p (g x)) = I.count p := total_perm (I.rename one) _
      |>.symm.trans (total_map I.list g (fun x => if p x then 1 else 0)) |>.symm

end Index
end Planar.QCircuit
