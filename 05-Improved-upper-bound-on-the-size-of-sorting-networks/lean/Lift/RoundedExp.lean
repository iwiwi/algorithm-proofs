module

public import Lift.RoundedLog

/-! # The two directed integer evaluations of the exponential -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Fixed

open Series

variable {U : Nat} {x y : Rat} {a b : Pair}

def expForward (U : Nat) (a : Pair) : Nat → Pair × Pair
  | 0 => (one U,one U)
  | n+1 =>
    let (v,s) := expForward U a n
    let u := divide (times U v a) (n+1)
    (u,add s u)

def expLoop (U : Nat) (a : Pair) : Nat → Pair → Pair
  | 0, s => s
  | n+1, s => expLoop U a n (add (one U) (divide (times U a s) (n+1)))

private theorem add₀ (x : Rat) : addend 0 x=1 := by simp only [addend,fac,Rat.pow_zero];grind

theorem forward (hu : 0<U) (h : Holds U a x) (n : Nat) :
    Holds U (expForward U a n).1 (addend n x) ∧ Holds U (expForward U a n).2 (series n x) := by
  induction n with
  | zero => rw [add₀];exact ⟨unit U,unit U⟩
  | succ n ih =>
    have hx := (ih.1.mul h hu).quot (Nat.succ_pos n)
    rw [← Series.recur,rat_mul_div_cancel (Rat.ne_of_gt (rat_natCast_pos (Nat.succ_pos n)))] at hx
    exact ⟨hx,ih.2.plus hx⟩

theorem horner (hu : 0<U) (h : Holds U a x) (n : Nat) (k : Holds U b y) :
    Holds U (expLoop U a n b) (series n x + addend n x*(y-1)) := by
  induction n generalizing b y with
  | zero =>
    rw [add₀,series,show (1:Rat)+1*(y-1)=y by grind]
    exact k
  | succ n ih =>
    have ht := ih ((unit U).plus ((h.mul k hu).quot (Nat.succ_pos n)))
    have he : series (n+1) x + addend (n+1) x*(y-1) =
        series n x + addend n x*(1+x*y/((n+1:Nat):Rat)-1) := by
      have h₀ := rat_div_mul_cancel (a:=x*y) (Rat.ne_of_gt (rat_natCast_pos (Nat.succ_pos n)))
      have h₁ := congrArg (fun v => v*y) (Series.recur n x)
      have h₂ := congrArg (fun v => addend n x*v) h₀
      apply mul_cancel (Rat.ne_of_gt (rat_natCast_pos (Nat.succ_pos n)))
      rw [series_eq n x];grind
    rw [he]
    exact ht

theorem positive_forward (U : Nat) (hu : 0<U) (v : Pair) (n : Nat) :
    0<(expForward U v n).2.lo := by
  induction n with
  | zero => exact hu
  | succ n h =>
    simp only [expForward,add]
    omega

/-- The two exponents of an interval may be evaluated separately.
The same uniform error is safe at zero, where in fact both methods
give one exactly. -/
def enclosure (U : Nat) (p : Pair) (x : Rat) :=
  ln (read U p.lo)≤ofRat x ∧ ofRat x≤ln (read U (p.hi+1))

private theorem complete {p : Pair} {f : Rat} (hu : 0<U) (pos : 0<p.lo)
    (hl : Holds U p f) (e : ln f≤ofRat x ∧ ofRat x≤ln (f+1/U)) : enclosure U p x := by
  have ht := rat_natCast_pos hu
  have hp : 0<read U p.lo := rat_div_pos (rat_natCast_pos pos) ht
  obtain ⟨h₀,h₁⟩ := hl.reads hu
  have hb : 0<f+1/U := by have := rat_div_pos (by decide : (0:Rat)<1) ht;grind
  unfold enclosure
  rw [next]
  exact ⟨le_trans (ln_mono hp h₀) e.1,le_trans e.2 (ln_mono hb (by grind))⟩

theorem exponential42 (hu : 0<U) (hu' : U=4398046511104) (h : Holds U a x) (hr : x≤3/4) :
    enclosure U (expForward U a 16).2 x := by
  exact complete hu (positive_forward _ hu _ _) (forward hu h 16).2
    (by subst U;exact exp42 (h.nonnegative hu) hr)

theorem positive_horner (hu : 0<U) (n : Nat) (v : Pair) (hv : 0<v.lo) :
    0<(expLoop U a n v).lo := by
  induction n generalizing v with
  | zero => exact hv
  | succ n h =>
    rw [expLoop]
    apply h
    simp only [one,add];omega

theorem exponential55 (hu : 0<U) (hu' : U=36028797018963968) (h : Holds U a x) (hr : x≤3/4) :
    enclosure U (expLoop U a 20 (one U)) x := by
  have ht := horner hu h 20 (unit U)
  rw [show (1:Rat)-1=0 by grind,Rat.mul_zero,Rat.add_zero] at ht
  exact complete hu (positive_horner hu _ (one _) hu) ht
    (by subst U;exact exp55 (h.nonnegative hu) hr)

end Fixed

end VariableTree.Analysis
