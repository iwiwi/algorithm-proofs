module

public import Lift.Holes

/-! # A dual marking weight for mixed and pure pairs -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


variable {K s Z l : Nat} {f u v w R : Rat}

def linear (u a : Rat) := 1-u+u*a
def pure (f t w : Rat) := (1-f)^2 + w*(2*(1-f)*(f*t)+(f*t)^2)
def relief (f w : Rat) := w+(1-w)*(1-f)^2

def tilt (u v R : Rat) := linear u R / linear u (R*v)

def dual (K s Z l : Nat) (v w R : Rat) :=
  let u := fraction s K
  let f := fraction Z K
  linear u R ^ (K-Z) * linear u (R*v) ^ Z * (R⁻¹)^s * relief f w ^ l

theorem linear_pos {x : Rat} (hu : 0 ≤ u) (hu' : u ≤ 1) (hx : 0 < x) :
    0 < linear u x := by
  unfold linear
  by_cases he : u=1
  · rw [he]; grind
  · have := rat_mul_nonneg hu (Rat.le_of_lt hx); grind

theorem linear_big {x : Rat} (hu : 0 ≤ u) (hx : 1 ≤ x) : 1 ≤ linear u x := by
  have := Rat.mul_le_mul_of_nonneg_left hx hu
  unfold linear; grind

theorem tilt_ge (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 < v) (hv' : v ≤ 1) (hR : 1 ≤ R) : 1 ≤ tilt u v R := by
  have hr : 0<R := by grind
  have hh := linear_pos hu hu' (rat_mul_pos hr hv)
  apply Rat.le_of_mul_le_mul_right _ hh
  rw [tilt,rat_div_mul_cancel (by grind)]
  have := Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_left hv' (Rat.le_of_lt hr)) hu
  unfold linear; grind

theorem square_nn (a : Rat) : 0 ≤ a^2 := by
  rcases (show 0 ≤ a ∨ a ≤ 0 from Rat.le_total) with h|h
  · exact Rat.pow_nonneg h
  · have := Rat.pow_nonneg (n:=2) (show 0 ≤ -a by grind); grind

theorem relief_nn (f : Rat) (hw : 0 ≤ w) (hw' : w ≤ 1) : 0 ≤ relief f w := by
  have := rat_mul_nonneg (by grind : 0 ≤ 1-w) (square_nn (1-f))
  unfold relief; grind

theorem dual_nn (K s Z l : Nat) (hs : s ≤ K) (hv : 0 < v) (hw : 0 ≤ w)
    (hw' : w ≤ 1) (hR : 1 ≤ R) : 0 ≤ dual K s Z l v w R := by
  have hr : 0<R := by grind
  have hu := ratio hs
  exact rat_mul_nonneg (rat_mul_nonneg (rat_mul_nonneg
    (Rat.pow_nonneg (Rat.le_of_lt (linear_pos hu.nn hu.le hr)))
    (Rat.pow_nonneg (Rat.le_of_lt (linear_pos hu.nn hu.le (rat_mul_pos hr hv)))))
    (Rat.pow_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hr))))
    (Rat.pow_nonneg (relief_nn _ hw hw'))

theorem pure_nn {t : Rat} (hf : 0 ≤ f) (hf' : f ≤ 1) (ht : 1 ≤ t) (hw : 0 ≤ w) :
    0 ≤ pure f t w := by
  have h := rat_mul_nonneg hf (show 0 ≤ t by grind)
  have := rat_mul_nonneg (by grind : 0 ≤ 1-f) h
  have h₂ : 0 ≤ (f*t)^2 := Rat.pow_nonneg h
  have := rat_mul_nonneg hw (by grind : 0 ≤ 2*(1-f)*(f*t)+(f*t)^2)
  have := square_nn (1-f); unfold pure; grind

theorem pure_le {t : Rat} (hf : 0 ≤ f) (ht : 1 ≤ t) (hw' : w ≤ 1) :
    pure f t w ≤ (linear f t)^2 * relief f w := by
  have hs := linear_big hf ht
  have he : 1 ≤ (linear f t)^2 := by
    have := Rat.mul_le_mul_of_nonneg_left hs (by grind : 0 ≤ linear f t)
    rw [Rat.pow_succ,Rat.pow_one]; grind
  have hb := Rat.mul_le_mul_of_nonneg_left he
    (rat_mul_nonneg (by grind : 0 ≤ 1-w) (square_nn (1-f)))
  unfold linear at *
  unfold relief pure; grind

theorem tilted_mean (hu : Ratio s K u) (hv : 0 < v) (hR : 1 ≤ R) :
    let t := tilt u v R
    let A := linear u R
    let x := linear f t * A⁻¹
    let y := linear f (t*v) * R * A⁻¹
    ((K-s:Nat):Rat)*(x-1) + s*(y-1) ≤ 0 := by
  have hr : 0<R := by grind
  have ha := linear_pos hu.nn hu.le hr
  have hb := linear_pos hu.nn hu.le (rat_mul_pos hr hv)
  have ht : tilt u v R * linear u (R*v) = linear u R := rat_div_mul_cancel (by grind)
  have he : (1-u)*linear f (tilt u v R) + u*linear f (tilt u v R*v)*R = linear u R := by
    generalize tilt u v R = t at *
    unfold linear at ht ⊢
    grind
  have hi := Rat.mul_inv_cancel _ (by grind : linear u R ≠ 0)
  have hm := congrArg (fun x : Rat => (K:Rat)*x*(linear u R)⁻¹) he
  dsimp only
  rw [← hu.minus,← hu.eq]; grind



theorem power_cancel {x : Rat} (hx : 0 < x) (j : Nat) : x^j*(x⁻¹)^j=1 := by
  rw [← power_product,Rat.mul_inv_cancel _ (by grind),one_power]

theorem reduce_tilt {A B t x y : Rat} (hK : 2*l+s=K) (hZ : Z ≤ K)
    (ha : 0 < A) (_hb : 0 < B) (hR : 0 < R) (ht : t * B = A)
    (hg : (x*A⁻¹)^(2*l) * (y*R*A⁻¹)^s ≤ 1) :
    x^(2*l)*y^s ≤ A^(K-Z)*B^Z*(R⁻¹)^s*t^Z := by
  have eq : A^(K-Z)*B^Z*(R⁻¹)^s*t^Z = A^K*(R⁻¹)^s := by
    have h : t^Z*B^Z=A^Z := by rw [← power_product,ht]
    have : A^(K-Z)*A^Z=A^K := by rw [← power_sum,Nat.sub_add_cancel hZ]
    rw [← this,← h]; grind
  rw [eq]
  rw [power_product,power_product,power_product] at hg
  have hh : (x^(2*l)*y^s) * ((A⁻¹)^K*R^s) ≤ 1 := by
    rw [← hK,power_sum]; grind
  have hp := Rat.pow_pos (n:=s) (Rat.inv_pos.mpr hR)
  have hc := rat_mul_le_mul_of_nonneg_right hh
    (Rat.le_of_lt (rat_mul_pos (rat_pow_pos ha K) hp))
  have hb' : ((A⁻¹)^K*R^s)*(A^K*(R⁻¹)^s)=1 := by
    have := power_cancel ha K
    have := power_cancel hR s
    grind
  rw [Rat.mul_assoc _ (_*R^s),hb',Rat.mul_one,Rat.one_mul] at hc
  exact hc

theorem tilt_bound (hK : 2*l+s=K) (hZ : Z ≤ K)
    (hv : 0 < v) (hv' : v ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) (hR : 1 ≤ R) :
    let t := tilt (fraction s K) v R
    let p := fraction Z K
    pure p t w ^ l * linear p (t*v) ^ s ≤ dual K s Z l v w R * t^Z := by
  have hu := ratio (k:=s) (n:=K) (by omega)
  have hp := ratio hZ
  let t := tilt (fraction s K) v R
  let p := fraction Z K
  let A := linear (fraction s K) R
  have ht : 1 ≤ t := tilt_ge hu.nn hu.le hv hv' hR
  have ht' : 0<t := by grind
  have hr : 0<R := by grind
  have ha : 0<A := linear_pos hu.nn hu.le hr
  have hb := linear_pos hu.nn hu.le (rat_mul_pos hr hv)
  have h₁ : 0 < linear p t := linear_pos hp.nn hp.le ht'
  have h₂ : 0 < linear p (t*v) := linear_pos hp.nn hp.le (rat_mul_pos ht' hv)
  have hg := geometric (rat_mul_pos h₁ (Rat.inv_pos.mpr ha))
    (rat_mul_pos (rat_mul_pos h₂ hr) (Rat.inv_pos.mpr ha))
    (tilted_mean (f:=p) hu hv hR)
  rw [show K-s = 2*l by omega] at hg
  have h₃ := reduce_tilt (t:=t) hK hZ ha hb hr (rat_div_mul_cancel (by grind)) hg
  have h₄ := rat_mul_le_mul_of_nonneg_right h₃ (rat_pow_nonneg (relief_nn p hw hw') l)
  have h₅ := rat_pow_le_pow (pure_nn hp.nn hp.le ht hw) (pure_le hp.nn ht hw') l
  have h₆ := rat_mul_le_mul_of_nonneg_right h₅ (Rat.le_of_lt (rat_pow_pos h₂ s))
  rw [power_product,iter_power] at h₆
  apply Rat.le_trans h₆
  unfold dual
  dsimp only [t,p,A] at *
  grind

end Sampling
end Profiles
end VariableTree
