module

public import Lift.UnitLogs

/-! # Binary exponentiation and the truncation to zero -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Fixed

open Series Scales

def PowerBounds (x l h : Rat) : Prop :=
  (l=0 ∨ 0<l ∧ ln l≤ofRat x*ln 2) ∧ 0<h ∧ ofRat x*ln 2≤ln h

variable {x f l h p q D : Rat} {U n : Nat}

theorem shift (e : PowerBounds f l h) (hd : 0<D)
    (de : ln D=ofRat (x-f)*ln 2) (ll : 0≤p) (lo : p≤D*l) (hi : D*h≤q) :
    PowerBounds x p q := by
  rw [ofRat_sub] at de
  obtain ⟨hl,hh,hu⟩ := e
  have hn := rat_mul_pos hd hh
  have ht := ln_mono hn hi
  rw [ln_mul hd hh] at ht
  refine ⟨?_,by grind,by grind⟩
  by_cases hz : p=0
  · exact .inl hz
  have hp : 0<p := by grind
  rcases hl with hz'|⟨ha,hb⟩
  · rw [hz'] at lo;grind
  have hv := ln_mono hp lo
  rw [ln_mul hd ha] at hv
  exact .inr ⟨hp,by grind⟩

theorem tiny (m : Nat) (hx : x≤ -(m:Rat)) : PowerBounds x 0 (1/2^m) := by
  have he := mul_le_right (ofRat_le_ofRat.mpr hx) (ln_nonneg (by decide : (1:Rat)≤2))
  rw [ofRat_neg] at he
  have hd := rat_pow_pos (by decide : (0:Rat)<2) m
  exact ⟨.inl rfl,rat_div_pos (by decide) hd,by
    rw [ln_div (by decide) hd,ln_pow (by decide),ln_one,scale_eq];grind⟩

def scaled (U n : Nat) (ell : Pair) := times U ⟨n,n⟩ ell

private theorem fraction (hu : 0<U) (hn : n<U) {ell s : Pair}
    (hl : ofRat (read U ell.lo)≤ln 2 ∧ ln 2≤ofRat (read U ell.hi))
    (hh : read U ell.hi≤3/4) (order : ell.lo≤ell.hi)
    (positive : 0<s.lo)
    (h₀ : ∀ y, Holds U (scaled U n ell) y → y≤3/4 → enclosure U s y) :
    PowerBounds (read U n) (read U s.lo) (read U (s.hi+1)) := by
  have ht := rat_natCast_pos hu
  have he : read U n≤1 := (rat_div_le_iff ht).mpr
    (by have := Rat.natCast_le_natCast.mpr (Nat.le_of_lt hn);grind)
  have hn₀ := (exact_value hu n).nonnegative hu
  have hr (j : Nat) (a : ell.lo≤j) (b : j≤ell.hi) :
      enclosure U s (read U n*read U j) := by
    have h₁ := (exact_value hu j).nonnegative hu
    have h₂ := rat_div_le_div_of_pos_right (Rat.natCast_le_natCast.mpr b) ht
    have h₃ := Rat.mul_le_mul_of_nonneg_right he h₁
    have h₄ : Holds U ell (read U j) := by
      unfold Holds read
      rw [rat_div_mul_cancel (Rat.ne_of_gt ht)]
      exact ⟨Rat.natCast_le_natCast.mpr a,Rat.natCast_le_natCast.mpr b⟩
    apply h₀ _ ((exact_value hu n).mul h₄ hu)
    change read U j ≤ read U ell.hi at h₂
    grind
  have h₅ := (hr _ (Nat.le_refl _) order).1
  have h₆ := (hr _ order (Nat.le_refl _)).2
  rw [embed_mul] at h₅ h₆
  exact ⟨.inr ⟨rat_div_pos (rat_natCast_pos positive) ht,
    le_trans h₅ (mul_le_left hl.1 (embed_nn hn₀))⟩,
    rat_div_pos (rat_natCast_pos (Nat.succ_pos _)) ht,
    le_trans (mul_le_left hl.2 (embed_nn hn₀)) h₆⟩

def ell42 : Pair := ⟨3048493539136,3048493539167⟩
def ell55 : Pair := ⟨24973259072661434,24973259072661440⟩

theorem frac42 (hu : U=4398046511104) (hn : n<U) :
    let p := (expForward U (scaled U n ell42) 16).2
    PowerBounds (read U n) (read U p.lo) (read U (p.hi+1)) := by
  subst U
  exact fraction (ell:=ell42) (by decide) hn base42 (by decide +kernel) (by decide +kernel)
    (positive_forward _ (by decide) _ _) (fun _ => exponential42 (by decide) rfl)

theorem frac55 (hu : U=36028797018963968) (hn : n<U) :
    let p := expLoop U (scaled U n ell55) 20 (one U)
    PowerBounds (read U n) (read U p.lo) (read U (p.hi+1)) := by
  subst U
  exact fraction (ell:=ell55) (by decide) hn base55 (by decide +kernel) (by decide +kernel)
    (positive_horner (by decide) _ (one _) (by decide +kernel))
    (fun _ => exponential55 (by decide) rfl)

end Fixed

end VariableTree.Analysis
