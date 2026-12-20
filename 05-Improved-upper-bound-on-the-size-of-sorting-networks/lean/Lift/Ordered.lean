module

public import Lift.Scalar

/-! # One fixed comparator list for all ordered keys -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit

universe u

namespace Ordered
variable {α : Type u} [LE α] [Std.IsLinearOrder α]

/-- Classical comparison suffices. The theorem needs no algorithm
for tie-breaking and no additional structure on the keys. -/
noncomputable def compareAt (a b : Nat) (x : Nat → α) : Nat → α := by
  classical
  exact fun i => if i=a then (if x a ≤ x b then x a else x b)
    else if i=b then (if x a ≤ x b then x b else x a) else x i

noncomputable def run : Net → (Nat → α) → Nat → α
  | [], x => x
  | (a,b) :: rest, x => run rest (compareAt a b x)

noncomputable def bit (c a : α) : Bool := by
  classical
  exact decide (c ≤ a)

omit [Std.IsLinearOrder α] in
theorem bit_true (c a : α) : bit c a = true ↔ c ≤ a := by
  classical
  simp [bit]

theorem bit_mono {c a b : α} (h : a ≤ b) (ha : bit c a = true) : bit c b = true :=
  (bit_true _ _).mpr (Std.le_trans ((bit_true _ _).mp ha) h)

theorem bit_gate (c : α) (a b : Nat) (x : Nat → α) :
    bit c ∘ compareAt a b x = applyCE a b (bit c ∘ x) := by
  funext i
  by_cases hx : x a ≤ x b
  · have h := bit_mono (c:=c) hx
    simp only [Function.comp_apply, compareAt, applyCE, hx]
    split
    · cases hu : bit c (x a) <;> cases hv : bit c (x b) <;> simp_all
    split
    · cases hu : bit c (x a) <;> cases hv : bit c (x b) <;> simp_all
    rfl
  · have h := bit_mono (c:=c) (Std.le_total.resolve_left hx)
    simp only [Function.comp_apply, compareAt, applyCE, hx]
    split
    · cases hu : bit c (x a) <;> cases hv : bit c (x b) <;> simp_all
    split
    · cases hu : bit c (x a) <;> cases hv : bit c (x b) <;> simp_all
    rfl

theorem bit_net (c : α) (g : Net) (x : Nat → α) :
    bit c ∘ run g x = applyCEs g (bit c ∘ x) := by
  induction g generalizing x with
  | nil => rfl
  | cons ab rest ih =>
    cases ab with
    | mk a b => rw [run, ih, bit_gate, applyCEs]

/-- Every legal Boolean sorter sorts any linearly ordered type. -/
theorem zero_one {n : Nat} {g : Net} (h : IsSortingNet n g)
    (x : Nat → α) (i j : Nat) (hij : i ≤ j) (hj : j < n) :
    run g x i ≤ run g x j := by
  let c := run g x i
  have hs := h.2 (bit c ∘ x) i j hij hj
  rw [← bit_net] at hs
  exact (bit_true _ _).mp (hs ((bit_true _ _).mpr (Std.le_refl _)))

open Profiles Profiles.Sampling ReserveLiftRate

/-- The uniform size estimate under the finite scalar condition of
the appendix. The order and input are quantified after the network. -/
theorem all_widths (h : LocalPrices scalar R0) :
    ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ∃ g : List (Nat × Nat),
      (∀ p ∈ g, p.1 < p.2 ∧ p.2 < n) ∧
      (∀ m : Nat, n ≤ 2^m → 100*g.length ≤ 667*n*m + C*n) ∧
      ∀ (β : Type u) [LE β] [Std.IsLinearOrder β] (x : Nat → β),
        ∀ i j, i ≤ j → j < n → run g x i ≤ run g x j := by
  obtain ⟨C, bound⟩ := upper_of_scalar h
  refine ⟨C, fun n hn => ?_⟩
  obtain ⟨g,hs,hc⟩ := bound n hn
  exact ⟨g,hs.1,hc,fun _ _ _ => zero_one hs⟩

end Ordered
end VariableTree
