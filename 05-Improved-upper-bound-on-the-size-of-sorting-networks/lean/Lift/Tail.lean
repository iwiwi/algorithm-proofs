module

public import Lift.Strip

/-! # Uniform control at densities near zero -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Strip

/-- The numerical witness gives P(p) and D(p)=P(p)/H(p) on the folded
interval. Only a crude algebraic envelope for P is needed. -/
structure Units where
  P : Rat → QReal
  D : Rat → QReal
  lower : ∀ p, 0≤p → p≤1/2 → ofRat p ≤ 2 * P p
  quartic : ∀ p, 0≤p → p≤1/2 → (P p)^4 ≤ (ofRat p)^3
  dpos : ∀ p, 0≤p → p≤1/2 → 0 ≤ D p
  eq : ∀ p, 0≤p → p≤1/2 → D p * HRat p = P p

variable {R : Nat} {p d : Rat} {x y : QReal}

private theorem prod_pos (hx : 0<x) (hy : 0<y) : 0<x*y :=
  Lean.Grind.OrderedRing.mul_pos hx hy

private theorem pow_le (hx : 0≤x) (hh : x≤y) (n : Nat) : x^n ≤ y^n := by
  have hy : 0≤y := le_trans hx hh
  suffices 0≤x^n ∧ x^n≤y^n from this.2
  induction n with
  | zero => exact ⟨by change (0:QReal)≤1;grind,le_refl 1⟩
  | succ n ih =>
    change 0≤x^n*x ∧ x^n*x≤y^n*y
    exact ⟨mul_nn ih.1 hx, le_trans (mul_le_left hh ih.1) (mul_le_right ih.2 hy)⟩

private theorem root (hy : 0<y) (h : x^4≤y^4) : x≤y := by
  have h₁ : 0<y*y := prod_pos hy hy
  have h₂ : 0<y*y*y := prod_pos h₁ hy
  apply Classical.byContradiction
  intro hn
  have h₃ : 0≤y := by grind
  have h₄ : y≤x := by grind
  have hx := le_trans h₃ h₄
  have h₅ := mul_le_right (pow_le h₃ h₄ 3) hx
  exact (mul_strict (show y<x from hn) h₂) (by grind)

theorem Units.nn (w : Units) (hp : 0≤p) (hp' : p≤1/2) : 0≤w.P p := by
  have := le_trans (embed_nn hp) (w.lower p hp hp')
  grind

theorem Units.unit (w : Units) (hp : 0≤p) (hp' : p≤1/2) : w.P p≤1 := by
  have h₁ := w.quartic p hp hp'
  have h₂ := pow_le (embed_nn hp) (ofRat_le_ofRat.mpr (show p≤1 by grind)) 3
  apply root (by exact embed_pos (show (0:Rat)<1 by decide))
  rw [embed_one] at h₂
  grind

/-- The tolerance in Tables is exactly 64 times this quantity. -/
def tiny (R : Nat) := (expense (2*R+7))⁻¹

theorem tiny_pos (R : Nat) : 0<tiny R := Rat.inv_pos.mpr (expense_pos _)

theorem tiny_eq (R : Nat) : ofRat (tolerance R) = 64*ofRat (tiny R) := by
  have h₁ : (scale R:Rat)=16*expense (2*R) := by
    rw [scale,Rat.natCast_mul,Rat.natCast_ofNat];rfl
  have h₂ : expense (2*R+7)=128*expense (2*R) := by
    rw [expense_add,show expense 7=128 by decide +kernel,Rat.mul_comm]
  have h₃ : tiny R * (128*expense (2*R))=1 := by
    rw [← h₂]; exact Rat.inv_mul_cancel _ (Rat.ne_of_gt (expense_pos _))
  have ht : tolerance R = 64*tiny R := by
    apply Rat.le_antisymm
    · rw [tolerance,rat_div_le_iff (rat_natCast_pos (scale_positive R)),h₁];grind
    · rw [tolerance,rat_le_div_iff (rat_natCast_pos (scale_positive R)),h₁];grind
  rw [ht,embed_mul];rfl

private theorem inv_step {u v : Rat} (hu : 0<u) (h : u≤v) : v⁻¹≤u⁻¹ := by
  have hv : 0<v := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (rat_inv_pos hu))
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hu)] at h₁
  apply Rat.le_of_mul_le_mul_right _ hv
  rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt hv)]

private theorem exp_power (a k : Nat) : expense (a*k) = (expense a)^k := by
  rw [expense,expense,Nat.pow_mul,Rat.natCast_pow]

private theorem inv_power (a k : Nat) : (expense (a*k))⁻¹=((expense a)⁻¹)^k := by
  have he : ((expense a)⁻¹)^k * expense (a*k)=1 := by
    rw [exp_power]
    generalize h : expense a = u
    have hu : u⁻¹*u=1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt (h ▸ expense_pos a))
    induction k with
    | zero => grind
    | succ n ih =>
      rw [Rat.pow_succ,Rat.pow_succ,show u⁻¹^n*u⁻¹*(u^n*u)=(u⁻¹^n*u^n)*(u⁻¹*u) by grind,hu]
      grind
  have hp := expense_pos (a*k)
  have := Rat.inv_mul_cancel _ (Rat.ne_of_gt hp)
  apply Rat.le_antisymm
  · exact Rat.le_of_mul_le_mul_right (by rw [this,he];grind) hp
  · exact Rat.le_of_mul_le_mul_right (by rw [this,he];grind) hp

theorem tail_error (hr : 512≤R) : (ofRat (eta R))^3 ≤ (ofRat (tiny R))^4 := by
  have h := inv_step (expense_pos ((2*R+7)*4))
    (expense_le (by omega : (2*R+7)*4≤3*R*3))
  rw [inv_power (3*R) 3,inv_power (2*R+7) 4] at h
  have he : ∀ (x : Rat) (k : Nat), ofRat (x^k)=(ofRat x)^k := by
    intro x k
    induction k with
    | zero => rw [show x^0=1 by grind];rfl
    | succ n ih => rw [Rat.pow_succ,embed_mul,ih];rfl
  rw [← he,← he,ofRat_le_ofRat]
  exact h



/-- When the parent is below eta both children admit cheap zero-slope entries. -/
theorem Units.small (w : Units) (hr : 512≤R) (hp : 0≤p) (hp' : p≤1/2)
    (h : p≤2*eta R) : w.P p≤2*ofRat (tiny R) := by
  have hv := embed_pos (tiny_pos R)
  have he := embed_nn (Rat.le_of_lt (eta_pos R))
  have h₁ := w.quartic p hp hp'
  have h₂ := pow_le (embed_nn hp) (ofRat_le_ofRat.mpr h) 3
  rw [embed_mul,embed_two] at h₂
  have h₃ := tail_error hr
  have h₄ : 0≤ofRat (eta R)^3 := by
    have := mul_nn (mul_nn he he) he
    grind
  apply root (by grind)
  grind

/-- Elsewhere the singular factor D is multiplied by eta. -/
theorem Units.charge (w : Units) (hr : 512≤R) (hp : 0≤p) (hp' : p≤1/2)
    (h : eta R≤p) : w.D p * ofRat (eta R)≤2*ofRat (tiny R) := by
  let t := ofRat (tiny R)
  let e := ofRat (eta R)
  have hv : 0<t := embed_pos (tiny_pos R)
  have he : 0≤e := embed_nn (Rat.le_of_lt (eta_pos R))
  have hm : e≤ofRat p := ofRat_le_ofRat.mpr h
  have h₀ : 0<ofRat p := embed_pos (by have := eta_pos R;grind)
  have h₁ : 0≤ofRat p := embed_nn hp
  have h₂ : 0≤ofRat p ^ 3 := by have := mul_nn (mul_nn h₁ h₁) h₁; grind
  have h₃ : 0≤e^3 := by have := mul_nn (mul_nn he he) he;grind
  have h₄ : 0≤e^4 := by have := mul_nn h₃ he;grind
  have h₅ := mul_le_right (w.quartic p hp hp') h₄
  have h₆ := mul_le_left hm h₃
  have h₇ := mul_le_right (show e^3≤t^4 from tail_error hr) h₁
  have h₈ := mul_le_left (show e^4≤t^4*ofRat p by grind) h₂
  have h₉ : w.P p*e≤t*ofRat p := by
    apply root (prod_pos hv h₀)
    grind
  have h₁₀ := mul_le_left (entropy_floor hp hp') (w.dpos p hp hp')
  rw [show w.D p*(2*HRat p)=2*(w.D p*HRat p) by grind,w.eq p hp hp'] at h₁₀
  have h₁₁ := mul_le_right h₁₀ he
  change w.D p * e ≤ 2*t
  apply cancel_q h₀
  grind

end Strip

end VariableTree.Analysis
