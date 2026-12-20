module

public import Lift.Allowance

/-! # The rounded trial test -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace StepCost

open Strip

/-- In the ordinary case a scalar price v and the rate z determine
the two components. On the tail one can instead pay a fee and omit
both component bounds and the split price. -/
inductive Method (T : Family) (h : History) (q m : Rat) (s : Bool)
    (g k zc : QReal) (x : Rat) (o : Offer) : Prop
  | ordinary {v : QReal} (pay : o.pay=false) (fee : o.premium=0)
      (rows : Rays T h q s x (ofRat m*o.weight) o.row v zc)
      (split : o.row.g≤g) (ray : v≤k)
  | tail (pay : o.pay=true) (rows : Mixture T h q o.row)
      (cost : o.cost m≤zc)

/-- Enclosures at a child. b and the limits on the split and the
scalar component price only require inequalities, so clipping and
downward rounding are allowed. zc is the cost charged for this child. -/
structure Child (w : Units) (T : Family) (p : Rat) (A : Plane) (u : QReal)
    (side : Bool) (h : History) (m q z : Rat) (o : Offer) (zc : QReal) where
  limits : Limits
  rates : Rates limits m z o.F
  weight : 2*o.weight*w.P p=w.P (light q)
  exchange : o.F*w.D (light q) ≤ w.D p
  fee : w.P (light q)*o.premium=o.charge q w
  b : o.row.b ≤ limits.f*(rhoQ*A.b+u)
  test : Method T h q m side (limits.g*u+limits.prev*component A side)
    (limits.k*u) zc limits.z o

variable {w : Units} {T : Family} {p m q z d : Rat} {A : Plane} {u zc : QReal}
    {s : Bool} {h : History} {o : Offer}

theorem quote (e : Child w T p A u s h m q z o zc)
    (ha : A.positive) (hu : 0≤u) (hm : 0≤m) (hz : z≤1) :
    Quote w T p A u s h m q z o ∧ o.cost m≤zc := by
  have r := e.rates
  have hb := r.b hm hu ha.1 e.b
  have hk := k_nn ha s
  have hx := Rat.le_trans r.high hz
  cases e.test with
  | ordinary pay fee rows split ray =>
    obtain ⟨hmix,hs,ho,upper⟩ := rows.read r.low hx
    refine ⟨⟨hmix,e.weight,e.exchange,e.fee,?_,?_,?_,?_⟩,?_⟩
    · simpa [Offer.used,pay] using hb
    · simpa [Offer.used,pay] using r.g hm hz hu hk split
    · simpa only [Offer.used,pay,Bool.false_eq_true,ite_false,hs] using r.same hm hz hu ray
    · simpa only [Offer.used,pay,Bool.false_eq_true,ite_false,ho] using r.other hm hz hu ray
    · unfold Offer.cost
      rw [fee];grind
  | tail pay rows cost =>
    have hn := r.nonnegative
    have hz₀ := Rat.le_trans r.low r.high
    have hn₁ := mul_nn hu (ln_nonneg (bend_bounds hz₀ hz).1)
    have hn₂ := mul_nn (mul_nn rho_nn hk) (embed_nn
      (show 0≤piece z from rat_div_nonneg hz₀ (by grind)))
    have hn₃ := mul_nn hn (show 0≤u*ln (bend z)+2*rhoQ*component A s*ofRat (piece z) by grind)
    have hn₄ := mul_nn hn (mul_nn hu (embed_nn hz₀))
    have hn₅ := mul_nn hn (mul_nn hu (embed_nn
      (show 0≤shape z from rat_div_nonneg (by grind) (by
        have := rat_mul_pos (by grind : 0<1+z) (by grind : 0<1+z)
        grind))))
    refine ⟨⟨rows,e.weight,e.exchange,e.fee,?_,?_,?_,?_⟩,cost⟩
    · simpa [Offer.used,pay] using hb
    · simp only [Offer.used,pay,ite_true];grind
    · cases s <;> simp only [Offer.used,pay,ite_true,component] <;> grind
    · cases s <;> simp only [Offer.used,pay,ite_true,component] <;> grind

/-- The final inequality can use a smaller parent intercept and
larger costs than the true interpolants. -/
structure Trial (w : Units) (T : Family) (h : History) (p d : Rat) (A : Plane) where
  invH : QReal
  inverse : invH * HRat p = 1
  nn : 0≤invH
  u : QReal
  positive : 0≤u
  cap : u≤9
  a : QReal
  i : QReal
  b : QReal
  bounds : Parent p d a i b
  B : Offer
  C : Offer
  l : QReal
  r : QReal
  left : Child w T p A u false h.lower h.weight (p-d) (d/(1-p)) B l
  right : Child w T p A u true h.upper h.reflect.weight (p+d) (d/p) C r
  pass : l+r+u*b ≤ rhoQ*(A.a+A.g*a+A.b*i)

private theorem weight_nn (h : History) : 0≤h.weight := by
  cases h <;> decide +kernel

/-- The last step from the directed bounds to an exchange at the
true p and d. It is independent of how the trials were found. -/
theorem Trial.exchange (x : Trial w T h p d A) (hp : 0<p) (hp' : p≤1/2)
    (hd : 0≤d) (hd' : d≤p) (ha : A.positive) :
    Exchange w T h p d A x.invH x.u x.B x.C := by
  have hz : d/(1-p) ≤ 1 := (rat_div_le_iff (by grind)).mpr (by grind)
  have hz' : d/p ≤ 1 := (rat_div_le_iff hp).mpr (by grind)
  obtain ⟨hl,hl'⟩ := quote x.left ha x.positive (weight_nn _) hz
  obtain ⟨hr,hr'⟩ := quote x.right ha x.positive (weight_nn _) hz'
  apply StepCost.exchange hp hp' hd hd' ha x.inverse x.nn x.positive x.cap hl hr x.bounds
  have := x.pass
  grind

end StepCost

end VariableTree.Analysis
