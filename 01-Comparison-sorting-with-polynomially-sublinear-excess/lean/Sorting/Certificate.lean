module

public import Sorting.Transcript
public import Sorting.Uniform

@[expose] public section

/-!
# A certificate stated entirely with Lean's built-in types

The last theorem can be stated in Lean without any imports. The proof
uses the sorting bound and its translation to prefix-dependent comparisons.
-/

namespace FiniteSorting
open Sorting

theorem factorial (n : Nat) : ((List.range n).map (fun i => i + 1)).prod = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

theorem integer_power {n d R : Nat} (hr : 1 ≤ R) :
    (d:ℝ) ≤ (n:ℝ)^(1-1/(R:ℝ)) ↔ d^R ≤ n^(R-1) := by
  have rp : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R from hr)
  have np : 0 ≤ (n:ℝ) := by positivity
  have base : 0 ≤ (n:ℝ)^(1-1/(R:ℝ)) := Real.rpow_nonneg np _
  have iden : ((n:ℝ)^(1-1/(R:ℝ)))^R = (n:ℝ)^(R-1) := by
    rw [← Real.rpow_mul_natCast np,← Real.rpow_natCast, Nat.cast_sub hr,
      Nat.cast_one, sub_mul, one_mul, div_mul_cancel₀ _ rp.ne']
  change _ ↔ d^R ≤ _
  rw [← Nat.cast_le (α := ℝ),Nat.cast_pow,Nat.cast_pow,← iden]
  exact ⟨fun hd => pow_le_pow_left₀ (by positivity) hd R,
    le_of_pow_le_pow_left₀ (Nat.ne_of_gt hr) base⟩

theorem excess_iff {n R : Nat} (hr : 1 ≤ R) :
    (D n:ℝ) ≤ (n:ℝ)^(1-1/(R:ℝ)) ↔
      ∀ m : Nat, ((List.range n).map (fun i => i + 1)).prod ≤ 2^m →
        (S n - m)^R ≤ n^(R-1) := by
  rw [integer_power hr, factorial]
  constructor
  · intro hd m hm
    have hi : info n ≤ m := Nat.clog_le_of_le_pow hm
    exact (Nat.pow_le_pow_left (Nat.sub_le_sub_left hi (S n)) R).trans hd
  · exact fun h => h (info n) (Nat.le_pow_clog (by decide) _)

theorem equivalence (n : Nat) {R : Nat} (hr : 1 ≤ R) :
    (D n:ℝ) ≤ (n:ℝ)^(1-1/(R:ℝ)) ↔
      ∃ h : Nat, ∃ code : (Fin n → Fin n) → Fin h → Bool, Legal code ∧
        ∀ m : Nat, ((List.range n).map (fun i => i + 1)).prod ≤ 2^m →
          (h - m)^R ≤ n^(R-1) := by
  rw [excess_iff hr]
  constructor
  · intro hd
    obtain ⟨code,hc⟩ := (minimum n).1
    exact ⟨S n,code,hc,hd⟩
  · rintro ⟨h,code,hc,hh⟩ m hm
    exact (Nat.pow_le_pow_left (Nat.sub_le_sub_right (lower hc) m) R).trans (hh m hm)

end FiniteSorting

-- Use exactly the two core instances chosen in the reference without Mathlib.
attribute [local instance 2200] instPowNat One.ofOfNat1

set_option exponentiation.threshold 5000 in
/-- Each bit is supplied by a comparison determined by the previous bits.
The code identifies every injective rank assignment. -/
theorem FiniteSorting.certificate (n : Nat) :
    let R : Nat := 10^(36:Nat)
    ∃ h : Nat, ∃ code : (Fin n → Fin n) → Fin h → Bool,
      (∀ r s, Function.Injective r → Function.Injective s → code r = code s → r = s) ∧
      (∀ k : Fin h, ∀ p : Fin h → Bool, ∃ a b : Fin n, a ≠ b ∧
        ∀ r, (∀ j : Fin h, j < k → code r j = p j) →
          (code r k = true ↔ r a < r b)) ∧
      (∀ m : Nat, ((List.range n).map (fun i => i + 1)).prod ≤ 2^m →
        (h - m)^R ≤ n^(R-1)) := by
  intro R
  have hr : 1 ≤ R := Nat.one_le_pow _ _ (by decide)
  have hp : (Sorting.D n:ℝ) ≤ (n:ℝ)^(1-1/(R:ℝ)) := by
    unfold R
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact Sorting.uniform_excess n
  obtain ⟨h,code,⟨sep,legal⟩,cost⟩ := (FiniteSorting.equivalence n hr).mp hp
  exact ⟨h,code,sep,legal,cost⟩
