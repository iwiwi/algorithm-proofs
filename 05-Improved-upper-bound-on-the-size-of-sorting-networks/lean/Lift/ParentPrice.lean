module

public import Lift.IntervalCost

/-! # Using rounded parent quantities in the value inequality -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace StepCost

open Strip

/-- The three numbers needed by the decision are the lower split
price a, lower relative entropy i and upper charge b. In the positive
remainder, e bounds d/H upwards and z₀,z₁ are rounded down. -/
structure Parent (p d : Rat) (a i b : QReal) where
  z₀ : Rat
  z₁ : Rat
  e : QReal
  low : z₀ ≤ d/(1-p)
  high : z₁ ≤ d/p
  cost : Estimate p (d/p) i
  lower : a*HRat p ≤ ofRat d * ln 2
  upper : ofRat d ≤ e*HRat p
  bound : e * ofRat (2-z₀-z₁) ≤ 128*(b-1+i+a)

variable {p d : Rat} {a i b : QReal}

private theorem small (hp : 0<p) (hd' : d≤p) : d/p≤1 :=
  (rat_div_le_iff hp).mpr (by grind)

theorem Parent.split (h : Parent p d a i b) (hp : 0<p) (hp' : p≤1/2)
    (hd : 0≤d) (hd' : d≤p) :
    i*HRat p ≤ IRat p d := by
  have hi := cost_lower hp hp' (rat_div_nonneg hd hp) (small hp hd') h.cost
  rw [Rat.mul_comm,rat_div_mul_cancel (Rat.ne_of_gt hp)] at hi
  exact hi

private theorem residual (h : Parent p d a i b) (hp : 0<p) (hp' : p≤1/2)
    (hd : 0≤d) (hd' : d≤p) :
    64 * ofRat (d*(2-d/(1-p)-d/p)/64) ≤ 128*(b-1+i+a)*HRat p := by
  have hz₁ := small hp hd'
  have hz₀ : d/(1-p)≤1 := small (by grind) (by grind)
  have hu := h.high
  have hl := h.low
  have h₁ := Rat.mul_le_mul_of_nonneg_left
    (show 2-d/(1-p)-d/p ≤ 2-h.z₀-h.z₁ by grind) hd
  have h₂ := mul_le_right h.upper (embed_nn (show 0≤2-h.z₀-h.z₁ by grind))
  have h₃ := mul_le_right h.bound (HRat_nonneg (Rat.le_of_lt hp) (show p≤1 by grind))
  have h₄ : 64 * ofRat (d*(2-d/(1-p)-d/p)/64) = ofRat (d*(2-d/(1-p)-d/p)) := by
    rw [times_comm,← show ofRat 64=64 from rfl,← embed_mul,
      rat_div_mul_cancel (show (64:Rat)≠0 by decide)]
  rw [h₄]
  refine le_trans (ofRat_le_ofRat.mpr h₁) ?_
  rw [embed_mul]
  grind

theorem Parent.fee (h : Parent p d a i b) (hp : 0<p) (hp' : p≤1/2)
    (hd : 0≤d) (hd' : d≤p) :
    Strip.charge p d ≤ 2*b*HRat p := by
  have h₀ := h.split hp hp' hd hd'
  have h₁ := residual h hp hp' hd hd'
  have h₂ := h.lower
  unfold Strip.charge
  grind

/-- A real parent row has nonnegative slopes. The value check uses
lower prices a and i on the right and an upper charge b on the left.
Under the individual child price bounds this is a complete Exchange. -/
theorem exchange {w : Units} {T : Family} {j : History} {A : Plane}
    {invH u : QReal} {B C : Offer}
    (hp : 0<p) (hp' : p≤1/2) (hd : 0≤d) (hd' : d≤p)
    (ha : A.positive) (hinv : invH*HRat p=1) (hn : 0≤invH)
    (hu : 0≤u) (hu' : u≤9)
    (hl : Quote w T p A u false j.lower j.weight (p-d) (d/(1-p)) B)
    (hr : Quote w T p A u true j.upper j.reflect.weight (p+d) (d/p) C)
    (h : Parent p d a i b)
    (pass : B.cost j.weight + C.cost j.reflect.weight + u*b ≤
        rhoQ*(A.a + A.g*a + A.b*i)) :
    Exchange w T j p d A invH u B C := by
  have h₁ : a ≤ ofRat d*ln 2*invH := by
    have := mul_le_right h.lower hn
    rw [times_assoc a, times_comm (HRat p),hinv] at this
    grind
  have h₂ : i ≤ IRat p d*invH := by
    have := mul_le_right (h.split hp hp' hd hd') hn
    rw [times_assoc i, times_comm (HRat p),hinv] at this
    grind
  have h₃ : Strip.charge p d*invH ≤ 2*b := by
    have := mul_le_right (h.fee hp hp' hd hd') hn
    rw [times_assoc (2*b), times_comm (HRat p),hinv] at this
    grind
  refine ⟨hinv,hu,hu',hl,hr,?_⟩
  have h₄ := mul_le_left h₁ ha.2.1
  have h₅ := mul_le_left h₂ ha.1
  have h₆ := mul_le_left h₃ hu
  have h₇ := mul_le_left (show A.a+A.g*a+A.b*i ≤
    A.a+A.g*ln 2*ofRat d*invH+A.b*IRat p d*invH by grind) rho_nn
  grind

end StepCost

end VariableTree.Analysis
