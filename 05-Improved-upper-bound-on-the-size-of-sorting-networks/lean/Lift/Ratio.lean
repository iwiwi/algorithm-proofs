module

public import Lift.Chord

/-! # The eight-term bound in the 55-bit replay -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

/-! The relative-entropy remainder at small signed density differences.
The proof uses inequalities for rational increments and telescopes over
the same partitions as the definition of the logarithm. No floating-point
operations or inspected checker outputs enter the argument. -/

namespace SmallRatio

def polynomial (v : Rat) : Rat :=
  v^2/2 - v^3/6 + v^4/12 - v^5/20 + v^6/30 - v^7/42 + v^8/56 - v^9/72

private def deriv (v : Rat) : Rat :=
  v - v^2/2 + v^3/3 - v^4/4 + v^5/5 - v^6/6 + v^7/7 - v^8/8

private def lower (v : Rat) : Rat := (v + polynomial v)/(1+v)

private theorem sq (x : Rat) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · exact Rat.pow_nonneg h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

/-- The paired monomials of degrees n+1 and n+2 have nonnegative
error above the tangent. Here e = x^(n-1), and H is the coefficient
of (x-y)^2 in y^(n+1)-x^(n+1)-(n+1)x^n(y-x). -/
private theorem pair {n x y H e : Rat} (hn : 0<n) (hx : x≤1)
    (hy : n*y≤1) (he : 0≤e) (hh : n*e≤H) :
    0 ≤ H/(n*(n+1)) - ((n+1)*x*e+y*H)/((n+1)*(n+2)) := by
  have hH : 0≤H := Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt hn) he) hh
  have ht : n*((n+1)*x*e+y*H) ≤ (n+2)*H := by
    have he' : n*(x*e) ≤ H := by
      have := Rat.mul_le_mul_of_nonneg_left
        (Rat.mul_le_mul_of_nonneg_right hx he) (Rat.le_of_lt hn)
      grind
    have := Rat.mul_le_mul_of_nonneg_left he' (show 0≤n+1 by grind)
    have := Rat.mul_le_mul_of_nonneg_right hy hH
    grind
  have h₁ : 0 < n+1 := by grind
  have h₂ : 0 < n+2 := by grind
  have hp := rat_mul_pos hn h₁
  have hq := rat_mul_pos h₁ h₂
  suffices ((n+1)*x*e+y*H)/((n+1)*(n+2)) ≤ H/(n*(n+1)) by grind
  rw [rat_div_le_iff hq]
  apply Rat.le_of_mul_le_mul_right _ hp
  have hu := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_of_lt h₁)
  have hv : H/(n*(n+1))*(n*(n+1))=H := rat_div_mul_cancel (Rat.ne_of_gt hp)
  rw [show H/(n*(n+1))*((n+1)*(n+2))*(n*(n+1))=
       H/(n*(n+1))*(n*(n+1))*((n+1)*(n+2)) by grind, hv]
  grind

private theorem tangent {x y : Rat} (hx : x≤1) (hy : y≤1/128) (hxy : 0≤x*y) :
    (y-x)*deriv x ≤ polynomial y - polynomial x := by
  let a := 3*x^2 + 2*(x*y) + y^2
  let b := 5*x^4 + 4*(x*y)*x^2 + y^2*a
  let c := 7*x^6 + 6*(x*y)*x^4 + y^2*b
  have xa := sq x
  have xb : 0 ≤ x^4 := by have := sq (x^2); grind
  have xc : 0 ≤ x^6 := by have := sq (x^3); grind
  have ya := sq y
  have ha : 3*x^2≤a := by unfold a; grind
  have hb : 5*x^4≤b := by
    have := Rat.mul_nonneg hxy xa
    have := Rat.mul_nonneg ya (show 0 ≤ a by grind)
    unfold b; grind
  have hc : 7*x^6≤c := by
    have := Rat.mul_nonneg hxy xb
    have := Rat.mul_nonneg ya (show 0 ≤ b by grind)
    unfold c; grind
  have h₁ := pair (n:=1) (H:=1) (e:=1) (x:=x) (y:=y)
    (by decide) hx (by grind) (by decide) (by grind)
  have h₃ := pair (n:=3) (x:=x) (y:=y) (by decide) hx (by grind) xa ha
  have h₅ := pair (n:=5) (x:=x) (y:=y) (by decide) hx (by grind) xb hb
  have h₇ := pair (n:=7) (x:=x) (y:=y) (by decide) hx (by grind) xc hc
  have h := Rat.mul_nonneg (sq (x-y))
    (Rat.add_nonneg (Rat.add_nonneg h₁ h₃) (Rat.add_nonneg h₅ h₇))
  unfold c b a at h
  unfold deriv polynomial
  grind


/-- x is the endpoint farther from zero and y is closer. -/
private theorem increment {x y : Rat} (hx : -1<x) (hy : -1<y)
    (hx' : x≤1/128) (hy' : y≤1/128) (hxy : 0≤x*y) (hs : 0≤(x-y)*x) :
    (y-x)/(1+y) ≤ lower y-lower x := by
  have hp : 0 < 1+x := by grind
  have hq : 0 < 1+y := by grind
  have lx : lower x*(1+x)=x+polynomial x := rat_div_mul_cancel (Rat.ne_of_gt hp)
  have ly : lower y*(1+y)=y+polynomial y := rat_div_mul_cancel (Rat.ne_of_gt hq)
  have hd : (1+x)*deriv x = polynomial x+x-x^9/9 := by
    unfold polynomial deriv; grind
  have ht := Rat.mul_le_mul_of_nonneg_left (tangent (by grind) hy' hxy) (Rat.le_of_lt hp)
  have he := Rat.mul_nonneg hs (sq (x^4))
  have hm : (y-x)*(polynomial x+x) ≤ (1+x)*(polynomial y-polynomial x) := by
    rw [show (1+x)*((y-x)*deriv x)=(y-x)*((1+x)*deriv x) by grind, hd] at ht
    grind
  rw [rat_div_le_iff hq]
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [show (lower y-lower x)*(1+y)*(1+x)=
      lower y*(1+y)*(1+x)-lower x*(1+x)*(1+y) by grind,lx,ly]
  grind


private def bound (v : Rat) (n : Nat) :=
  sumRange n (fun j => v / ((n : Rat) + (j : Rat)*v))

private theorem telescope {v : Rat} (hl : -1/128 ≤ v) (hr : v≤1/128)
    {n : Nat} (hn : 0<n) : lower v ≤ bound v n := by
  let h := v/(n:Rat)
  let t := fun j : Nat => (j:Rat)*h
  have hN := rat_natCast_pos hn
  have he : (n:Rat)*h=v := by rw [Rat.mul_comm]; exact rat_div_mul_cancel (Rat.ne_of_gt hN)
  have hz : lower (t 0) = 0 := by
    have : t 0 = 0 := by unfold t; rw [Rat.natCast_ofNat,Rat.zero_mul]
    rw [this]; decide +kernel
  have hi : ∀ j, j≤n → -1<t j ∧ t j≤1/128 := by
    intro j hj
    have hj' := Rat.natCast_le_natCast.mpr hj
    have hj0 := rat_natCast_nonneg j
    unfold t
    by_cases hp : 0 ≤ h
    · have := Rat.mul_nonneg hj0 hp
      have := Rat.mul_le_mul_of_nonneg_right hj' hp
      grind
    · have := Rat.mul_nonneg hj0 (show 0≤ -h by grind)
      have := Rat.mul_le_mul_of_nonneg_right hj' (show 0≤ -h by grind)
      grind
  have hs := sumRange_telescope n (fun i => lower (t i))
  rw [show t n = v from he,hz,show lower v-0=lower v by grind] at hs
  rw [← hs]
  apply sumRange_mono
  intro j hj
  have hr1 := hi (j+1) hj
  have hr0 := hi j (by omega)
  have step : t (j+1)=t j+h := by unfold t; rw [Rat.natCast_add];grind
  have hh : 0≤h*t j := by
    have := Rat.mul_nonneg (rat_natCast_nonneg j) (sq h)
    unfold t; grind
  have hc : 0≤t (j+1)*t j := by rw [step]; have := sq (t j); grind
  have hd : 0≤(t (j+1)-t j)*t (j+1) := by rw [step]; have := sq h; grind
  have hu := increment hr1.1 hr0.1 hr1.2 hr0.2 hc hd
  have hv : (n:Rat)+(j:Rat)*v = (n:Rat)*(1+t j) := by unfold t; grind
  rw [hv,← he,rat_mul_div_mul_left (Rat.ne_of_gt hN) (by grind)]
  rw [show t j-t (j+1)= -h by grind, Rat.div_def,Rat.neg_mul,← Rat.div_def] at hu
  grind

private theorem negative (v : Rat) (n : Nat) :
    bound v n = -darbouxLo (1+v) 1 n := by
  have hn : ∀ f : Nat → Rat, sumRange n (fun i => - f i) = -sumRange n f := by
    intro f
    induction n with
    | zero => simp [sumRange]
    | succ k ih => rw [sumRange,sumRange,ih];grind
  unfold bound darbouxLo
  rw [← hn, ← sumRange_rev n (fun j => v/((n:Rat)+(j:Rat)*v))]
  refine sumRange_congr n _ _ fun j hj => ?_
  have he := congrArg (fun k : Nat => (k:Rat))
    (show n-1-j+(j+1)=n from by omega)
  rw [Rat.natCast_add] at he
  rw [show (n:Rat)*(1+v)+((j+1:Nat):Rat)*(1-(1+v))=(n:Rat)+((n-1-j:Nat):Rat)*v by grind,
      show 1-(1+v)= -v by grind,Rat.div_def,Rat.div_def,Rat.neg_mul]
  grind



private theorem log {v : Rat} (hl : -1/128 ≤ v) (hr : v≤1/128) :
    ofRat (lower v) ≤ ln (1+v) := by
  by_cases hv : 0≤v
  · have hv' : 1≤1+v := by grind
    rw [ln_of_ge_one hv']
    intro ε hε
    obtain ⟨N, hN, ht⟩ := rat_exists_div_lt (sq v) hε
    refine ⟨N, fun n hn => ?_⟩
    change lower v ≤ darbouxLo 1 (1+v) (n+1)+ε
    have h₁ := telescope hl hr (Nat.succ_pos n)
    have h₂ := darbouxHi_sub_darbouxLo_le (by decide) hv' (Nat.succ_pos n)
    have hu := rat_div_le_div_of_nonneg_left (sq v) (rat_natCast_pos hN)
      (Rat.natCast_le_natCast.mpr (by omega : N ≤ n+1))
    have hw : bound v (n+1)=darbouxHi 1 (1+v) (n+1) := by
      unfold bound darbouxHi
      rw [show 1+v-1=v by grind, Rat.mul_one]
    rw [hw] at h₁
    rw [show 1+v-1=v by grind, Rat.mul_one,Rat.mul_one,← show v^2=v*v by grind] at h₂
    grind
  · rw [ln_of_lt_one (by grind) (by grind)]
    suffices intInv (1+v) 1 (by grind) (by grind) ≤ ofRat (-lower v) by
      rw [ofRat_neg] at this; grind
    intro ε hε
    refine ⟨0,fun n _ => ?_⟩
    change darbouxLo (1+v) 1 (n+1) ≤ -lower v+ε
    have := telescope hl hr (Nat.succ_pos n)
    rw [negative] at this; grind

/-- The numerator of the truncated ratio used for small arguments
by the supplementary arithmetic checker is a lower bound, including
at zero. Division by the positive absolute value preserves the bound. -/
theorem eight_terms {v : Rat} (hl : -1/128 ≤ v) (hr : v≤1/128) :
    ofRat (polynomial v) ≤ ofRat (1+v)*ln (1+v) - ofRat v := by
  have h := mul_le_left (log hl hr) (embed_nn (show 0≤1+v by grind))
  have he : (1+v)*lower v=v+polynomial v := by
    rw [Rat.mul_comm]; exact rat_div_mul_cancel (by grind)
  rw [← embed_mul,he,ofRat_add] at h
  grind

end SmallRatio

end VariableTree.Analysis
