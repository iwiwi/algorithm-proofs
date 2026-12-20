module

public import Lift.BarSeries

/-! # The exponential series as a finite rational polynomial -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Series

def fac : Nat → Rat
 | 0 => 1
 | n+1 => fac n*((n+1:Nat):Rat)

theorem fac_pos (n : Nat) : 0<fac n := by
  induction n with
  | zero => exact (by decide : (0:Rat)<1)
  | succ n h => exact rat_mul_pos h (rat_natCast_pos (Nat.succ_pos n))

def addend (n : Nat) (x : Rat) := x^n/fac n

def series : Nat → Rat → Rat
  | 0, _ => 1
  | n+1, x => series n x+addend (n+1) x

def envelope (n : Nat) (x : Rat) := series n x+2*addend (n+1) x

variable {x y : Rat}

theorem addend_zero (n : Nat) : addend (n+1) 0=0 := by
  rw [addend,Rat.pow_succ,Rat.mul_zero,Rat.div_def,Rat.zero_mul]

theorem series_zero (n : Nat) : series n 0=1 := by
  induction n with
  | zero => rfl
  | succ n h => rw [series,h,addend_zero,Rat.add_zero]

theorem envelope_zero (n : Nat) : envelope n 0=1 := by
  rw [envelope,series_zero,addend_zero];grind

theorem addend_nn (hx : 0≤x) (n : Nat) : 0≤addend n x :=
  rat_div_nonneg (rat_pow_nonneg hx n) (fac_pos _)

theorem series_pos (hx : 0≤x) (n : Nat) : 0<series n x := by
  induction n with
  | zero => exact (by decide : (0:Rat)<1)
  | succ n h => rw [series];have := addend_nn hx (n+1);grind

theorem envelope_pos (hx : 0≤x) (n : Nat) : 0<envelope n x := by
  have := series_pos hx n
  have := addend_nn hx (n+1)
  unfold envelope
  grind

theorem recur (n : Nat) (x : Rat) : addend (n+1) x *((n+1:Nat):Rat) = addend n x*x := by
  have h₀ := rat_div_mul_cancel (a:=x^n) (Rat.ne_of_gt (fac_pos n))
  have h₁ := rat_div_mul_cancel (a:=x^(n+1)) (Rat.ne_of_gt (fac_pos (n+1)))
  rw [fac,Rat.pow_succ] at h₁
  have := congrArg (fun a => a*x) h₀
  apply mul_cancel (Rat.ne_of_gt (fac_pos n))
  rw [addend,addend,fac,Rat.pow_succ];grind

theorem series_eq (n : Nat) (x : Rat) : series (n+1) x=series n x+addend (n+1) x := rfl

theorem term_step (hx : 0≤x) (he : x≤y) (n : Nat) :
    addend n x*(y-x)≤addend (n+1) y-addend (n+1) x ∧
    addend (n+1) y-addend (n+1) x≤addend n y*(y-x) := by
  obtain ⟨hl,hu⟩ := powers hx he n
  have h₀ : addend n x*fac n=x^n := rat_div_mul_cancel (Rat.ne_of_gt (fac_pos n))
  have h₁ : addend n y*fac n=y^n := rat_div_mul_cancel (Rat.ne_of_gt (fac_pos n))
  have h₂ := congrArg (fun a => a*((n+1:Nat):Rat)*(y-x)) h₀
  have h₃ := congrArg (fun a => a*((n+1:Nat):Rat)*(y-x)) h₁
  rw [show addend (n+1) y-addend (n+1) x=(y^(n+1)-x^(n+1))/fac (n+1) from rat_div_sub_div,rat_le_div_iff (fac_pos _),
    rat_div_le_iff (fac_pos _),fac]
  grind

theorem series_step (hx : 0≤x) (he : x≤y) (n : Nat) :
    series n x*(y-x) ≤ series (n+1) y-series (n+1) x ∧
    series (n+1) y-series (n+1) x≤series n y*(y-x) := by
  induction n with
  | zero =>
    have h₀ : addend 1 x=x := by have := recur 0 x;simp only [addend,fac] at *;grind
    have h₁ : addend 1 y=y := by have := recur 0 y;simp only [addend,fac] at *;grind
    simp only [series,h₀,h₁];grind
  | succ n h =>
    have ht := term_step hx he (n+1)
    rw [series_eq (n+1) y,series_eq (n+1) x]
    constructor
    · rw [series_eq n x];rw [series_eq n x] at h;grind
    · rw [series_eq n y];rw [series_eq n y] at h;grind

theorem envelope_step (hx : 0≤x) (he : x≤y) (hr : y≤1) (n : Nat) :
    envelope (n+1) x*(y-x) ≤ envelope (n+1) y-envelope (n+1) x := by
  have ha := (series_step hx he n).1
  have hb := (term_step hx he (n+1)).1
  have hc := recur (n+1) x
  have hd := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans he hr) (addend_nn hx (n+1))
  have hf := Rat.mul_le_mul_of_nonneg_left
    (show (2:Rat)≤((n+1+1:Nat):Rat) by exact_mod_cast (show 2≤n+1+1 by omega))
    (addend_nn hx (n+1+1))
  have hg := Rat.mul_le_mul_of_nonneg_right (show 2*addend (n+1+1) x≤addend (n+1) x by grind)
    (show 0≤y-x by grind)
  unfold envelope
  rw [series_eq n x] at ha ⊢
  grind

end Series

end VariableTree.Analysis
