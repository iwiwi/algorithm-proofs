module

public import Sorting.Pooling.Full
public import Sorting.Certificate

@[expose] public section

/-!
# The optimum, the excess and a certificate involving only built-in Lean types
-/

namespace Sorting.Pooling
open Finset

noncomputable section


theorem power_excess (n : ℕ) :
    (D n:ℝ) ≤ constant*(n:ℝ)^(1-1/81221 : ℝ) := by
  obtain ⟨t,ht,hb⟩ := ComparisonSorting.power_bound.{0} n
  have hs := (Nat.cast_le (α := ℝ) |>.mpr
    (ComparisonSorting.optimal_le ht (h := t.height) (fun _ _ => t.cost_le_height _))).trans hb
  rw [ComparisonSorting.exact_excess]
  linarith only [hs,Nat.le_ceil (Real.logb 2 (n.factorial:ℝ))]

theorem scaled_power {d R n C : ℕ} (hr : 1 ≤ R)
    (hc : (d:ℝ) ≤ C*(n:ℝ)^(1-1/(R:ℝ))) :
    d^R ≤ C^R*n^(R-1) := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (show 0 < R from hr)
  have hn := Nat.cast_nonneg (α := ℝ) n
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hc R
  rw [mul_pow,←Real.rpow_mul_natCast hn,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne',
    ←Nat.cast_one (R := ℝ),← Nat.cast_sub hr, Real.rpow_natCast] at h
  exact_mod_cast h

set_option exponentiation.threshold 90000 in
theorem code_bound (n m : ℕ)
    (h : ((List.range n).map (fun i => i+1)).prod ≤ 2^m) :
    (S n - m)^81221 ≤ constant^81221*n^81220 := by
  rw [FiniteSorting.factorial] at h
  have he := Nat.sub_le_sub_left (show info n ≤ m from Nat.clog_le_of_le_pow h) (S n)
  apply (Nat.pow_le_pow_left he 81221).trans
  apply scaled_power (R := 81221) (by decide)
  rw [Nat.cast_ofNat]
  exact power_excess n

end
end Sorting.Pooling

namespace ComparisonSorting
universe u

theorem power_solution :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ t : Tree n, Sorts.{u} t ∧
      (t.height:ℝ) ≤ Real.logb 2 (n.factorial:ℝ) +
        C*(n:ℝ)^(1-1/81221 : ℝ) :=
  bridge Sorting.Pooling.achieved

theorem power_extension :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (s : Finset (Fin n)) (prior : Fin n → Fin n → Prop),
      ∃ t : Tree n, Completes.{u} t s prior ∧
        (t.height:ℝ) ≤ Real.logb 2 ((n.factorial:ℝ)/s.card.factorial) +
          C*((n-s.card:ℕ):ℝ)^(1-1/81221 : ℝ) :=
  bridge_insertion Sorting.Pooling.achieved

end ComparisonSorting

attribute [local instance 2200] instPowNat One.ofOfNat1

set_option exponentiation.threshold 90000 in
theorem FiniteSorting.power_solution :
    ∃ C : Nat, 0 < C ∧ ∀ n : Nat, ∃ h : Nat, ∃ code : (Fin n → Fin n) → Fin h → Bool,
      (∀ r s, Function.Injective r → Function.Injective s → code r = code s → r = s) ∧
      (∀ k : Fin h, ∀ p : Fin h → Bool, ∃ a b : Fin n, a ≠ b ∧
        ∀ r, (∀ j : Fin h, j < k → code r j = p j) →
          (code r k = true ↔ r a < r b)) ∧
      (∀ m : Nat, ((List.range n).map (fun i => i + 1)).prod ≤ 2^m →
        (h - m)^(81221:Nat) ≤ C^(81221:Nat)*n^(81220:Nat)) := by
  refine ⟨Sorting.Pooling.constant,Sorting.Pooling.constant_pos,fun n => ?_⟩
  obtain ⟨code,h₀,h₁⟩ := (FiniteSorting.minimum n).1
  exact ⟨Sorting.S n,code,h₀,h₁,Sorting.Pooling.code_bound n⟩

