module

public import Lift.MixtureCost

/-! # Verifying the four rounded price allowances -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace StepCost

open Strip

/-- The five lower allowances sent to the second arithmetic verifier.
They are measured in the price units of the data, after dividing by
the history multiplier. -/
structure Limits where
  z : Rat
  f : QReal
  g : QReal
  k : QReal
  prev : QReal

structure Rates (l : Limits) (m z : Rat) (F : QReal) : Prop where
  nonnegative : 0≤F
  low : 0≤l.z
  high : l.z≤z
  F_limit : ofRat m*l.f ≤ F
  G_limit : ofRat m*ln 2*l.g ≤ F*ln (bend l.z)
  K_limit : 5*ofRat m*l.k ≤ F*(ofRat l.z+ofRat (shape l.z))
  P_limit : ofRat m*ln 2*l.prev ≤ 2*F*rhoQ*ofRat (piece l.z)

variable {s : Bool} {l : Limits} {m z : Rat} {F u k p v : QReal}

private theorem embedded (hx : 0≤l.z) :
    (1+3*ofRat (fraction l.z))*(ofRat l.z+ofRat (shape l.z))=5*ofRat l.z ∧
    (4-3*ofRat (fraction l.z))*(ofRat l.z+ofRat (shape l.z))=5*ofRat (shape l.z) := by
  obtain ⟨ha,hb⟩ := fraction_identity hx
  have h := congrArg ofRat ha
  have g := congrArg ofRat hb
  simp only [embed_mul,ofRat_add,ofRat_sub,embed_one] at h g
  exact ⟨h,g⟩

theorem Rates.same (r : Rates l m z F) (hm : 0≤m) (hz : z≤1) (hu : 0≤u)
    (hv : v≤l.k*u) :
    ofRat m*((1+3*ofRat (fraction l.z))*v) ≤ F*(u*ofRat z) := by
  let c := 1+3*ofRat (fraction l.z)
  have h₀ : 0≤c := by
    have := embed_nn (fraction_range r.low (Rat.le_trans r.high hz)).1
    unfold c;grind
  have h₁ := mul_le_right r.K_limit h₀
  rw [times_assoc F, times_comm (ofRat l.z+_), (embedded r.low).1] at h₁
  have h₂ := mul_le_right h₁ hu
  have h₃ := mul_le_left hv (mul_nn (embed_nn hm) h₀)
  have h₄ := mul_le_left (ofRat_le_ofRat.mpr r.high) (mul_nn r.nonnegative hu)
  unfold c at *
  grind

theorem Rates.other (r : Rates l m z F) (hm : 0≤m) (hz : z≤1) (hu : 0≤u)
    (hv : v≤l.k*u) :
    ofRat m*((4-3*ofRat (fraction l.z))*v) ≤ F*(u*ofRat (shape z)) := by
  let c := 4-3*ofRat (fraction l.z)
  have h₀ : 0≤c := by
    have := ofRat_le_ofRat.mpr (fraction_range r.low (Rat.le_trans r.high hz)).2
    rw [embed_one] at this
    unfold c;grind
  have h₁ := mul_le_right r.K_limit h₀
  rw [times_assoc F, times_comm (ofRat l.z+_), (embedded r.low).2] at h₁
  have h₂ := mul_le_right h₁ hu
  have h₃ := mul_le_left hv (mul_nn (embed_nn hm) h₀)
  have h₄ := mul_le_left (ofRat_le_ofRat.mpr (shape_mono r.low r.high hz)) (mul_nn r.nonnegative hu)
  unfold c at *
  grind

theorem Rates.g (r : Rates l m z F) (hm : 0≤m) (hz : z≤1) (hu : 0≤u) (hk : 0≤k)
    (hp : p≤l.g*u+l.prev*k) :
    ofRat m*(ln 2*p) ≤ F*(u*ln (bend z)+2*rhoQ*k*ofRat (piece z)) := by
  have h₀ := mul_le_right r.G_limit hu
  have h₁ := mul_le_right r.P_limit hk
  have h₂ := mul_le_left hp (mul_nn (embed_nn hm) (ln_nonneg (by decide : (1:Rat)≤2)))
  have h₃ := mul_le_left (bend_mono r.low r.high hz) (mul_nn r.nonnegative hu)
  have h₄ := mul_le_left (ofRat_le_ofRat.mpr (piece_mono r.low r.high))
    (mul_nn (mul_nn r.nonnegative rho_nn) hk)
  grind

theorem Rates.b (r : Rates l m z F) (hm : 0≤m) (hu : 0≤u) (hk : 0≤k)
    (hp : p≤l.f*(rhoQ*k+u)) :
    ofRat m*p ≤ F*(rhoQ*k+u) := by
  have h₁ := mul_le_right r.F_limit (show 0≤rhoQ*k+u by have := mul_nn rho_nn hk;grind)
  have h₂ := mul_le_left hp (embed_nn hm)
  grind

end StepCost

end VariableTree.Analysis
