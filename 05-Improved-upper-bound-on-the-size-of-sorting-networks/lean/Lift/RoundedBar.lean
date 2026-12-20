module

public import Lift.RoundedExp

/-! # Rounding the two complement estimates -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Fixed

open Series Scales

variable {U : Nat} {x y : Rat} {a b : Pair}

def lossLoop (U : Nat) (p : Pair) : Nat → Pair → Pair
  | 0, s => s
  | n+1, s => lossLoop U p n
      (times U p (add s (divide (one U) ((n+1)*(n+2)))))

theorem loss_bound (hu : 0<U) (h : Holds U a x) (n : Nat) (k : Holds U b y) :
    Holds U (lossLoop U a n b) (1-Series.complement n x+x^n*y) := by
  induction n generalizing b y with
  | zero =>
    rw [Series.complement,Rat.pow_zero,show (1:Rat)-1+1*y=y by grind]
    exact k
  | succ n ih =>
    have hp := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos (n+1))
    have ht := ih (h.mul (k.plus ((unit U).quot hp)) hu)
    have h₀ : term n x/((n+2:Nat):Rat) = x^(n+1)*(1/(((n+1)*(n+2):Nat):Rat)) := by
      rw [term,rat_div_div (Rat.ne_of_gt (rat_natCast_pos (Nat.succ_pos n)))
        (Rat.ne_of_gt (rat_natCast_pos (Nat.succ_pos (n+1)))),Rat.natCast_mul,
        Rat.div_def,Rat.div_def]
      grind
    rw [Series.complement,h₀,Rat.pow_succ]
    apply Eq.mp _ ht
    congr 1 <;> grind

theorem complement55 (hu : 0<U) (hu' : U=36028797018963968)
    (h : Holds U a x) (hr : x≤1/16) :
    let p := lossLoop U a 14 zero
    ofRat (1-read U (p.hi+1))≤bar x ∧ bar x≤ofRat (1-read U p.lo) := by
  have hx := small55 (h.nonnegative hu) hr
  obtain ⟨l,g⟩ := (loss_bound hu h 14 (empty U)).reads hu
  rw [Rat.mul_zero,Rat.add_zero] at l g
  dsimp only
  rw [next]
  subst U
  constructor
  · exact le_trans (ofRat_le_ofRat.mpr (by grind)) hx.1
  · exact le_trans hx.2 (ofRat_le_ofRat.mpr (by grind))

theorem complement42 (hu : 0<U) (h : Holds U a x) (hr : x≤1/2) :
    let p := divide a 2
    let q := divide (times U a a) 2
    ofRat (1-read U p.hi-read U q.hi)≤bar x ∧ bar x≤ofRat (1-read U p.lo) := by
  have hx := small42 (h.nonnegative hu) hr
  obtain ⟨l,g⟩ := (h.quot (by decide : 0<2)).reads hu
  have ht := (((h.mul h hu).quot (by decide : 0<2)).reads hu).2
  simp only [Rat.natCast_ofNat] at l g ht
  exact ⟨le_trans (ofRat_le_ofRat.mpr (by grind)) hx.1,
    le_trans hx.2 (ofRat_le_ofRat.mpr (by grind))⟩

private theorem zero_ceil (n : Nat) : SmallRatio.ceilQuot 0 n=0 := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold SmallRatio.ceilQuot
    rw [Nat.zero_add,Nat.add_sub_cancel]
    exact Nat.div_eq_of_lt (Nat.lt_succ_self _)

theorem exp_at_zero (U n : Nat) : expLoop U zero n (one U)=one U := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [expLoop,show add (one U) (divide (times U zero (one U)) (n+1))=one U by
      simp [times,one,zero,divide,add,zero_ceil]]
    exact ih

end Fixed

end VariableTree.Analysis
