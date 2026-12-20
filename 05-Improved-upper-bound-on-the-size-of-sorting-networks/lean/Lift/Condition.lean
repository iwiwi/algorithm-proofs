module

public import Lift.Progress

/-! # The finite hypothesis for a matching tree -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit


/-!
This module defines a sufficient condition for the compressor. The
inequalities are checked at a single internal node, after dividing
the two multipliers by rho. The only data required of the valuation
are bounded integers. Nothing in the hypothesis mentions the network
that will be built by pruning the tree.
-/

abbrev Word (n : Nat) := Fin n → Bool
abbrev Bits := Nat → Bool
abbrev Net := List (Nat × Nat)

variable {n m d R : Nat} {h : History} {T : Tree d m}

def minority (x : Word n) := min (weight x) (n-weight x)

/-- A price in units of one over scale times width. The lower bound
assesses the cost of rounding this whole block to a constant. -/
def Admissible (R : Nat) (x : Word n) (A : Nat) : Prop :=
  minority x * scale R ≤ 2^43*A ∧ A ≤ 9*scale R*n

/-- The valuation may use even the discarded portion of the tree.
At a split, only the chosen history and the current permutation are
used to specify the two subproblems. -/
inductive Witness (R : Nat) : {d m : Nat} → (T : Tree d m) → History →
    Word (width d m) → Nat → Prop
  | leaf {m : Nat} {x : Word m} {A : Nat} {h : History} (ha : Admissible R x A) :
      Witness R (.leaf m) h x A
  | node {d m : Nat} {T₀ T₁ : Tree d m}
      {π : Fin (2*width d m) → Fin (2*width d m)}
      {h : History} {x : Word (2*width d m)} {A A₀ A₁ : Nat}
      (ha : Admissible R x A)
      (hl : Witness R T₀ h.lower (leftHalf (x ∘ π)) A₀)
      (hr : Witness R T₁ h.upper (rightHalf (x ∘ π)) A₁)
      (hc : h.rate*A₀ + h.reflect.rate*A₁ ≤ (A:Rat) + 16*(2*(width d m:Rat))) :
      Witness R (.node π T₀ T₁) h x A

theorem Witness.bounds {x : Word (width d m)} {A : Nat} (h₁ : Witness R T h x A) :
    Admissible R x A := by cases h₁ with | leaf ha | node ha => exact ha

/-- A complete tree, fixed before the entering word, with a valuation
on each run. This is a finite combinatorial assertion at a given R. -/
def Condition (R : Nat) : Prop :=
  ∃ T : Tree (32*R) (2^(6*R)), ValidTree T ∧
    ∀ x, ∃ A, Witness R T .middle x A

/-- Budget for the number of mismatches at the output. -/
def Limit (R d n : Nat) (a : Rat) (A N : Nat) : Prop :=
  (N:Rat) * threshold R * scale R ≤
    2^43 * (a*A + d*(threshold R:Rat)*16*n)

theorem Limit.stop {q A : Nat} {x : Word n} {a : Rat}
    (ha : Admissible R x A) (hp : Progress R q a) (hq : target R ≤ q) (d : Nat) :
    Limit R d n a A (minority x) := by
  have h₁ := Rat.natCast_le_natCast.mpr ha.1
  simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at h₁
  have h₂ := rat_mul_le_mul_of_nonneg_right (hp.finish hq) (nn A)
  have h₃ := rat_mul_le_mul_of_nonneg_right h₁ (nn (threshold R))
  have h₄ := rat_mul_nonneg
    (rat_mul_nonneg (rat_mul_nonneg (nn d) (nn (threshold R))) (by decide : (0:Rat) ≤ 16)) (nn n)
  have h₅ : (2:Rat)^43=8796093022208 := by decide +kernel
  unfold Limit
  rw [h₅] at h₃ ⊢; grind

theorem Limit.join {a a₀ a₁ : Rat} {q A A₀ A₁ N₀ N₁ : Nat}
    (ha : Progress R q a) (h₀ : a₀ ≤ a*h.rate) (h₁ : a₁ ≤ a*h.reflect.rate)
    (hc : h.rate*A₀ + h.reflect.rate*A₁ ≤ (A:Rat) + 16*(2*(n:Rat)))
    (hu : Limit R d n a₀ A₀ N₀) (hv : Limit R d n a₁ A₁ N₁) :
    Limit R (d+1) (2*n) a A (N₀+N₁) := by
  have h₂ := rat_mul_le_mul_of_nonneg_right h₀ (nn A₀)
  have h₃ := rat_mul_le_mul_of_nonneg_right h₁ (nn A₁)
  have h₄ := rat_mul_le_mul_of_nonneg_right ha.limit (nn n)
  have h₅ := Rat.mul_le_mul_of_nonneg_left hc ha.nonneg
  simp only [Limit,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat,
    show (2:Rat)^43=8796093022208 by decide +kernel] at hu hv ⊢
  grind

end VariableTree
