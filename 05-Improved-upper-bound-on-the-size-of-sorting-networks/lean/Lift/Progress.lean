module

public import Lift.Weights

/-! # From integer charge to growth of the potential multiplier -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit


/-- The weight is clipped at the target to control additive errors. -/
structure Progress (R q : Nat) (a : Rat) : Prop where
  nonneg : 0 ≤ a
  limit : a ≤ (threshold R : Rat)
  power : (2:Rat)^(min q (target R)) ≤ a^unitBits

variable {R q : Nat} {a : Rat}

theorem threshold_pos (R : Nat) : 0 < (threshold R : Rat) :=
  rat_natCast_pos (Nat.pow_pos (by decide))

theorem threshold_power (R : Nat) :
    (threshold R : Rat)^unitBits = (2:Rat)^(target R) := by
  rw [← Rat.natCast_pow,threshold,target,← Nat.pow_mul,Rat.natCast_pow,Rat.natCast_ofNat]

theorem pow_mono {m n : Nat} (h : m ≤ n) : (2:Rat)^m ≤ (2:Rat)^n := by
  simpa only [Rat.natCast_pow,Rat.natCast_ofNat] using
    (Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide : 0<2) h))

theorem Progress.start (R : Nat) : Progress R 0 1 := by
  refine ⟨by decide,?_,?_⟩
  · exact Rat.natCast_le_natCast.mpr (Nat.pow_pos (by decide))
  · rw [Nat.zero_min,Rat.pow_zero]
    have : ∀ k : Nat, (1:Rat)^k=1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Rat.pow_succ,ih,Rat.mul_one]
    rw [this]; exact Rat.le_refl

theorem Progress.finish (ha : Progress R q a) (hq : target R ≤ q) :
    (threshold R : Rat) ≤ a := by
  apply power_reflect (threshold_pos R) ha.nonneg (k:=unitBits) (by decide)
  have h := ha.power
  rwa [Nat.min_eq_right hq,← threshold_power] at h

theorem Progress.step (ha : Progress R q a) (hq : q < target R) (h : History) :
    ∃ a' : Rat, Progress R (q+h.cost) a' ∧ a' ≤ a*h.rate := by
  rcases (show a*h.rate ≤ (threshold R : Rat) ∨ (threshold R : Rat) ≤ a*h.rate from
    Rat.le_total) with hh|hh
  · have he := ha.power; rw [Nat.min_eq_left (Nat.le_of_lt hq)] at he
    refine ⟨_,⟨rat_mul_nonneg ha.nonneg (Rat.le_of_lt h.positive),hh,?_⟩,Rat.le_refl⟩
    have h₁ := rat_mul_le_mul_of_nonneg_right he
      (Rat.pow_nonneg (n:=h.cost) (by decide : (0:Rat) ≤ 2))
    have h₂ := Rat.mul_le_mul_of_nonneg_left h.growth (Rat.pow_nonneg (n:=unitBits) ha.nonneg)
    rw [power_product]
    apply Rat.le_trans (pow_mono (Nat.min_le_left _ _))
    rw [power_sum]; exact Rat.le_trans h₁ h₂
  · refine ⟨_,⟨Rat.le_of_lt (threshold_pos R),Rat.le_refl,?_⟩,hh⟩
    rw [threshold_power]; exact pow_mono (Nat.min_le_right _ _)

end VariableTree
