module

public import Lift.FixedPoint

/-! # Direct and Horner logarithm evaluations with directed rounding -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Fixed

open Series

variable {U n : Nat} {x y : Rat} {a b : Pair}

/-- The quotient (x-1)/(x+1) for x=N/U. -/
def argument (U N : Nat) := divide (multiple (N-U) (one U)) (N+U)

theorem ratio {N : Nat} (hu : 0<U) (h : U≤N) :
    Holds U (argument U N) ((read U N-1)/(read U N+1)) := by
  have h₀ := ((unit U).scale (N-U)).quot (show 0<N+U by omega)
  have hs : ((N-U:Nat):Rat)=(N:Rat)-U := by
    have ht := congrArg (fun n : Nat => (n:Rat)) (Nat.sub_add_cancel h)
    rw [Rat.natCast_add] at ht;grind
  rw [hs,Rat.natCast_add,Rat.mul_one] at h₀
  have he : read U N*U=(N:Rat) := rat_div_mul_cancel (Rat.ne_of_gt (rat_natCast_pos hu))
  have ht : (read U N-1)/(read U N+1)=((N:Rat)-U)/((N:Rat)+U) := by
    have hg := rat_mul_div_mul_left (a:=read U N-1) (b:=read U N+1)
      (Rat.ne_of_gt (rat_natCast_pos hu))
      (by have := (exact_value hu N).nonnegative hu;grind)
    rw [← hg]
    rw [show (U:Rat)*(read U N-1)=N-U by grind,show (U:Rat)*(read U N+1)=N+U by grind]
  rw [ht]
  exact h₀

/-- In the primary checker terms arrive in increasing order. -/
def direct (U : Nat) (a : Pair) : Nat → Pair × Pair
  | 0 => (a,zero)
  | n+1 =>
    let (v,s) := direct U a n
    (times U v (times U a a),add s (divide v (2*n+1)))

theorem direct_bound (hu : 0<U) (h : Holds U a x) (n : Nat) :
    Holds U (direct U a n).1 (x^(2*n+1)) ∧ Holds U (direct U a n).2 (poly 2 n x) := by
  induction n with
  | zero =>
    simp only [direct,poly,Nat.mul_zero,Nat.zero_add,Rat.pow_one]
    exact ⟨h,empty U⟩
  | succ n ih =>
    have ht := ih.1.mul (h.mul h hu) hu
    have hs := ih.2.plus (ih.1.quot (Nat.succ_pos (2*n)))
    rw [show 2*(n+1)+1=2*n+1+2 by omega,sum_pow x (2*n+1) 2,show x^2=x*x by grind]
    exact ⟨ht,hs⟩

/-- The second checker evaluates the polynomial in x² backwards. -/
def oddLoop (U : Nat) (s : Pair) : Nat → Pair → Pair
  | 0, v => v
  | n+1, v => oddLoop U s n (add (divide (one U) (2*n+1)) (times U s v))

private theorem backward (hu : 0<U) (h : Holds U a x) (n : Nat) (k : Holds U b y) :
    Holds U (times U (multiple 2 a) (oddLoop U (times U a a) n b))
      (2*(poly 2 n x + x^(2*n+1)*y)) := by
  induction n generalizing b y with
  | zero =>
    have ht := (h.scale 2).mul k hu
    simp only [oddLoop,poly,Nat.mul_zero,Nat.zero_add,Rat.pow_one]
    rw [show 2*(0+x*y)=(2:Nat)*x*y by grind]
    exact ht
  | succ n ih =>
    have v := ((unit U).quot (Nat.succ_pos (2*n))).plus ((h.mul h hu).mul k hu)
    have z := ih v
    rw [oddLoop]
    have ed : term (2*n) x=x^(2*n+1)*(1/((2*n+1:Nat):Rat)) := by
      simp only [term,Rat.div_def];grind
    rw [poly,ed,show 2*(n+1)+1=2*n+1+2 by omega,sum_pow x (2*n+1) 2,show x^2=x*x by grind]
    apply Eq.mp _ z
    simp only [Nat.succ_eq_add_one]
    congr 1 <;> grind

def logDirect (U N : Nat) := multiple 2 (direct U (argument U N) 15).2

def logHorner (U N : Nat) :=
  let a := argument U N
  times U (multiple 2 a) (oddLoop U (times U a a) 20 zero)

private theorem domain {N : Nat} (hu : 0<U) (h : U≤N) (hh : N≤2*U) :
    1≤read U N ∧ read U N≤2 := by
  have h₁ := Rat.natCast_le_natCast.mpr h
  have h₂ := Rat.natCast_le_natCast.mpr hh
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at h₂
  rw [read,rat_le_div_iff (rat_natCast_pos hu),rat_div_le_iff (rat_natCast_pos hu)];grind



private theorem rounded_log {p : Pair} {f : Rat} (hu : 0<U) (hl : Holds U p f)
    (e : ofRat f≤ln x ∧ ln x ≤ ofRat (f+1/U)) :
    ofRat (read U p.lo)≤ln x ∧ ln x≤ofRat (read U (p.hi+1)) := by
  obtain ⟨h₀,h₁⟩ := hl.reads hu
  rw [next]
  exact ⟨le_trans (ofRat_le_ofRat.mpr h₀) e.1,le_trans e.2 (ofRat_le_ofRat.mpr (by grind))⟩

theorem direct42 (N : Nat) (hu : 0<U) (hu' : U=4398046511104) (h : U≤N) (hh : N≤2*U) :
    let p := logDirect U N
    ofRat (read U p.lo)≤ln (read U N) ∧ ln (read U N)≤ofRat (read U (p.hi+1)) := by
  obtain ⟨hl,hr⟩ := domain hu h hh
  have hx := (direct_bound hu (ratio hu h) 15).2.scale 2
  exact rounded_log hu hx (by subst U;exact log42 hl hr)

theorem horner55 (N : Nat) (hu : 0<U) (hu' : U=36028797018963968) (h : U≤N) (hh : N≤2*U) :
    let p := logHorner U N
    ofRat (read U p.lo)≤ln (read U N) ∧ ln (read U N)≤ofRat (read U (p.hi+1)) := by
  obtain ⟨hl,hr⟩ := domain hu h hh
  have hx := backward hu (ratio hu h) 20 (empty U)
  rw [Rat.mul_zero,Rat.add_zero] at hx
  exact rounded_log hu hx (by subst U;exact log55 hl hr)

end Fixed

end VariableTree.Analysis
