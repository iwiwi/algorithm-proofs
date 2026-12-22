module
public import Reach.PairCode

@[expose] public section

/-! Intersection labels for strict order. At a level with zero residual on the lower side, a special shared token stops the comparison. -/
namespace Reach.Compare
open Alg Word
variable {x y z w i j k m n : Nat} {I X Y Z : Type} {Γ : Env I} {a b : I → Nat}
abbrev Port := Nat × Nat

def low (i x : Nat) : List Port :=
  if x = 0 then [(i,0)] else
    ((if x%2 = 0 then [(i,x/2+1)] else []) ++ low (i+1) (x/2))
termination_by x
decreasing_by omega

def high (i y : Nat) : List Port :=
  if y = 0 then [] else
    ((i,0) :: ((if y%2 = 1 then [(i,y/2+1)] else []) ++ high (i+1) (y/2)))
termination_by y
decreasing_by omega

theorem low_at (i x j k : Nat) : (j,k) ∈ low i x ↔
    (j = i ∧ ((x = 0 ∧ k = 0) ∨ (x ≠ 0 ∧ x%2 = 0 ∧ k = x/2+1))) ∨
    (x ≠ 0 ∧ (j,k) ∈ low (i+1) (x/2)) := by
  rw [low]
  by_cases h : x = 0
  · simp [h]
  rw [ite_eq_right h]
  split <;> simp_all <;> grind

theorem high_at (i y j k : Nat) : (j,k) ∈ high i y ↔
    y ≠ 0 ∧ ((j = i ∧ (k = 0 ∨ (y%2 = 1 ∧ k = y/2+1))) ∨ (j,k) ∈ high (i+1) (y/2)) := by
  rw [high]
  by_cases h : y = 0
  · simp [h]
  rw [ite_eq_right h]
  split <;> simp_all <;> grind

theorem low_after (h : (j,k) ∈ low i x) : i ≤ j := by
  induction x using Nat.strongRecOn generalizing i with
  | ind x ih =>
    rcases (low_at ..).mp h with ⟨rfl,_⟩ | ⟨u,v⟩
    · exact Nat.le_refl _
    have := ih _ (by omega) v
    omega

theorem high_after (h : (j,k) ∈ high i y) : i ≤ j := by
  induction y using Nat.strongRecOn generalizing i with
  | ind y ih =>
    obtain ⟨n,⟨rfl,_⟩|b⟩ := (high_at ..).mp h
    · exact Nat.le_refl _
    have := ih _ (by omega) b
    omega

def joint (i x y : Nat) (v : Port) := v ∈ low i x ∧ v ∈ high i y

theorem joint_head (h : joint i x y (i,k)) :
    (x = 0 ∧ 0 < y ∧ k = 0) ∨
    (x ≠ 0 ∧ x%2 = 0 ∧ y%2 = 1 ∧ x/2 = y/2 ∧ k = x/2+1) := by
  have a := (low_at ..).mp h.1
  have b := (high_at ..).mp h.2
  have c : (i,k) ∉ low (i+1) (x/2) := fun e => Nat.not_succ_le_self _ (low_after e)
  have d : (i,k) ∉ high (i+1) (y/2) := fun e => Nat.not_succ_le_self _ (high_after e)
  grind

theorem joint_tail (h : joint i x y (j,k)) (e : j ≠ i) :
    x ≠ 0 ∧ y ≠ 0 ∧ joint (i+1) (x/2) (y/2) (j,k) := by
  have a := (low_at ..).mp h.1
  have b := (high_at ..).mp h.2
  unfold joint; grind

theorem joint_order {v : Port} (h : joint i x y v) : x < y := by
  obtain ⟨j,k⟩ := v
  induction x using Nat.strongRecOn generalizing i y with
  | ind x ih =>
    by_cases e : j=i
    · subst j; have := joint_head h; omega
    obtain ⟨u,_,t⟩ := joint_tail h e
    have := ih _ (by omega) t
    omega

end Reach.Compare
