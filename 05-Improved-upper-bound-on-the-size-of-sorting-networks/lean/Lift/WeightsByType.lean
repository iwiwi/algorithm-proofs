module

public import Lift.ColorBound

/-! # Charging prescribed marks with independent weights -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


variable {n k : Nat} {p q : Rat}

def fraction (k n : Nat) : Rat := (k:Rat) / n

structure Ratio (k n : Nat) (p : Rat) : Prop where
  count : k ≤ n
  nn : 0 ≤ p
  le : p ≤ 1
  eq : n * p = (k:Rat)

theorem ratio (h : k ≤ n) : Ratio k n (fraction k n) := by
  by_cases hn : n=0
  · subst n; rw [show k=0 by omega]; exact ⟨Nat.le_refl _,by decide +kernel,
      by decide +kernel,by decide +kernel⟩
  have hp := rat_natCast_pos (Nat.pos_of_ne_zero hn)
  refine ⟨h, rat_div_nonneg (nn _) hp, (rat_div_le_iff hp).mpr ?_,?_⟩
  · rw [Rat.one_mul]; exact Rat.natCast_le_natCast.mpr h
  · rw [fraction,Rat.mul_comm,rat_div_mul_cancel (by grind)]

theorem Ratio.minus (h : Ratio k n p) : n * (1-p) = ((n-k:Nat):Rat) := by
  have e : ((n-k:Nat):Rat) + k = n := by rw [← Rat.natCast_add,Nat.sub_add_cancel h.count]
  have := h.eq; grind

theorem Ratio.mode (h : Ratio k n p) :
    1 ≤ ((n+1:Nat):Rat) * ((choose n k:Rat) * ((1-p)^(n-k) * p^k)) := by
  by_cases hn : n=0
  · subst n
    have ha := h.count
    rw [show k=0 by omega,Rat.pow_zero,Rat.pow_zero]; decide +kernel
  have hc := rat_natCast_pos (Nat.pos_of_ne_zero hn)
  apply Rat.le_of_mul_le_mul_right _ (rat_pow_pos hc n)
  have e : (n:Rat)^n = (n:Rat)^(n-k) * (n:Rat)^k := by
    rw [← power_sum,Nat.sub_add_cancel h.count]
  have h₁ := binom_mode_lower h.count
  have h₂ : (1-p)^(n-k) * p^k * (n:Rat)^n = (k:Rat)^k * ((n-k:Nat):Rat)^(n-k) := by
    rw [e,← h.eq,← h.minus,power_product,power_product]
    grind
  rw [Rat.one_mul,Rat.mul_assoc,Rat.mul_assoc,h₂]
  exact h₁

/-- The base rates p and q are the proportions of marks among the
zeros and the ones. The tilts r and s may be chosen freely. -/
def marking (p q r s : Rat) : Metric
  | (false,false) => 1-p
  | (false,true) => p*r
  | (true,false) => 1-q
  | (true,true) => q*s

def loss (N k : Nat) : Rat := ((N-k+1:Nat):Rat)*((k+1:Nat):Rat)

theorem loss_nn (N k : Nat) : 0 ≤ loss N k := rat_mul_nonneg (nn _) (nn _)

theorem tilted_cost (x : Row n) {r s : Rat}
    (hp : Ratio (occ x (false,true)) (n-weight (bits x)) p)
    (hq : Ratio (occ x (true,true)) (weight (bits x)) q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r^(occ x (false,true)) * s^(occ x (true,true)) ≤
      loss n (weight (bits x)) * ((colors x:Rat) * cost (marking p q r s) x) := by
  have hh := cap_mul hp.mode hq.mode (by decide) (by decide)
  have hm := rat_mul_le_mul_of_nonneg_right hh
    (rat_mul_nonneg (rat_pow_nonneg hr (occ x (false,true))) (rat_pow_nonneg hs (occ x (true,true))))
  have h₀ := color_zeros x
  have h₁ := color_ones x
  rw [show n-weight (bits x)-occ x (false,true) = occ x (false,false) by omega,
    show weight (bits x)-occ x (true,true) = occ x (true,false) by omega,
    Rat.one_mul,Rat.one_mul] at hm
  simp only [loss,colors,Rat.natCast_mul,cost,marking,power_product]
  apply Rat.le_trans hm
  grind

theorem tilted (x : Row (2*n)) {t : Penalty} (ht : ∀ a b, 0 ≤ t a b) {r s : Rat}
    (hp : Ratio (occ x (false,true)) (2*n-weight (bits x)) p)
    (hq : Ratio (occ x (true,true)) (weight (bits x)) q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (i : Nat) :
    r^(occ x (false,true)) * s^(occ x (true,true)) * fixed x t i ≤
      loss (2*n) (weight (bits x)) * (transition n (weight (bits x)) i *
        total (matrix (marking p q r s) t) n (weight (bits x)) i) := by
  have h : ∀ c, 0 ≤ marking p q r s c := by
    rintro ⟨a,b⟩
    cases a <;> cases b
    · have := hp.le; rw [marking]; grind
    · exact rat_mul_nonneg hp.nn hr
    · have := hq.le; rw [marking]; grind
    · exact rat_mul_nonneg hq.nn hs
  apply Rat.le_trans (rat_mul_le_mul_of_nonneg_right (tilted_cost x hp hq hr hs) (fixed_nn x ht i))
  rw [Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left (color_bound x h ht i) (loss_nn _ _)

theorem geometric {u v : Rat} {a b : Nat} (hu : 0 < u) (hv : 0 < v)
    (h : (a:Rat)*(u-1) + b*(v-1) ≤ 0) : u^a * v^b ≤ 1 := by
  apply le_of_ln_le (rat_mul_pos (rat_pow_pos hu a) (rat_pow_pos hv b)) (by decide)
  rw [ln_mul (Rat.pow_pos hu) (Rat.pow_pos hv),ln_pow hu,ln_pow hv,ln_one]
  have hm := QReal.add_le_add
    (QReal.smul_le_smul_of_nonneg (nn a) (ln_le_sub_one hu))
    (QReal.smul_le_smul_of_nonneg (nn b) (ln_le_sub_one hv))
  rw [QReal.ofRat_smul,QReal.ofRat_smul,← QReal.ofRat_add] at hm
  exact QReal.le_trans hm (QReal.ofRat_le_ofRat.mpr h)

end Sampling
end Profiles
end VariableTree
