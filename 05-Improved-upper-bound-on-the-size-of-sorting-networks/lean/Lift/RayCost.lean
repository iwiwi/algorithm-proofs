module

public import Lift.Near

/-! # The third entropy term on either side of the zero -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace StepCost

open SmallRatio

variable {p t a b l u : Rat} {neg : Bool} {c : QReal}

def mag (p t : Rat) (neg : Bool) := delta p t neg * p / ((1-p)*(1-p))

/-- It is safe to use the lower p endpoint in the fraction and the
lower absolute distance to the zero line in the numerator. The two
minima need not occur at the same point. -/
theorem mag_bounds (hp : 0<p) (hp' : p≤1/2) (ht : 0≤t) (ht' : t≤1)
    (near : Near p t a b neg) (hl : 0≤l) (hl' : l≤p)
    (hu : 0≤u) (hr : u*((1-l)*(1-l)) ≤ delta a b neg*l) :
    u≤mag p t neg ∧ mag p t neg≤1 := by
  have h : 0<1-p := by grind
  have h₁ := delta_le near
  have h₂ := Rat.mul_le_mul_of_nonneg_right h₁.2 hl
  have h₃ := Rat.mul_le_mul_of_nonneg_left hl' (Rat.le_trans h₁.1 h₁.2)
  have h₄ : (1-p)*(1-p)≤(1-l)*(1-l) := by
    have v : 1-p≤1-l := by grind
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right v (Rat.le_of_lt h))
      (Rat.mul_le_mul_of_nonneg_left v (by grind))
  constructor
  · apply (rat_le_div_iff (rat_mul_pos h h)).mpr
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h₄ hu)
      (Rat.le_trans hr (Rat.le_trans h₂ h₃))
  · have m := argument_range hp hp' ht ht'
    have he : signed (mag p t neg) neg = argument p t := arg_scaled hp' t neg
    unfold signed at he
    cases neg <;> grind

/-- Only an inequality at the rounded argument needs to be checked.
For u>0 it propagates by convexity. At zero the returned value is zero. -/
structure Support (u : Rat) (neg : Bool) (w : QReal) : Prop where
  pos : 0≤u
  nn : 0≤w
  zero : u=0 → w=0
  point : ofRat u*w ≤ divergence (signed u neg)

theorem Support.expand (s : Support u neg c) {v : Rat} (hv : u≤v) (hv' : v≤1) :
    ofRat v*c ≤ divergence (signed v neg) := by
  by_cases hz : u=0
  · have hz' := s.zero hz
    have h : -1≤signed v neg := by
      unfold signed
      cases neg <;> grind
    by_cases he : signed v neg = -1
    · rw [divergence,he,show (1:Rat)+ -1=0 by grind,embed_zero,ofRat_neg,embed_one,hz'];grind
    have := divergence_nn (show -1<signed v neg by grind)
    grind
  have h := mul_le_left s.point (embed_nn (Rat.le_trans s.pos hv))
  have h' := ray neg s.pos hv hv'
  apply Classical.byContradiction
  intro hn
  have hh := mul_strict (show divergence (signed v neg)<ofRat v*c from hn)
    (embed_pos (show 0<u from by have := s.pos;grind))
  apply hh
  grind

theorem support8 (n U : Nat) (neg : Bool) (hu : 0<U) (hn : 128*n≤U) :
    Support ((n:Rat)/U) neg (ofRat ((integerBound n U neg : Rat)/U)) := by
  have h := rat_natCast_pos hu
  refine ⟨rat_div_nonneg (rat_natCast_nonneg n) h,?_,?_,?_⟩
  · apply embed_nn
    exact rat_div_nonneg (Rat.intCast_nonneg.mpr (by unfold integerBound;omega)) h
  · intro hz
    have he : (n:Rat)/U*U=n := rat_div_mul_cancel (Rat.ne_of_gt h)
    have ht : (n:Rat) ≤ (0:Nat) := by rw [hz] at he;grind
    have : n=0 := Nat.eq_zero_of_le_zero (Rat.natCast_le_natCast.mp ht)
    rw [this,zero_bound,Rat.intCast_zero,show (0:Rat)/U=0 by simp [Rat.div_def],embed_zero]
  · have he := rounded_bound n U neg hu hn
    dsimp only at he
    rw [embed_mul] at he
    grind

/-- Restoring the scale (1-p)^2 gives the quantity that appears in
the exact split identity, including v=0 and v=-1. -/
theorem third (hp : 0<p) (hp' : p≤1/2) (ht : 0≤t) (ht' : t≤1)
    (near : Near p t a b neg) (hl : 0≤l) (hl' : l≤p)
    (hr : u*((1-l)*(1-l)) ≤ delta a b neg*l) (s : Support u neg c) :
    ofRat p*ofRat (delta a b neg)*c ≤
      ofRat ((1-p)*(1-p))*divergence (argument p t) := by
  obtain ⟨h₁,h₂⟩ := mag_bounds hp hp' ht ht' near hl hl' s.pos hr
  have h := s.expand h₁ h₂
  have he : signed (mag p t neg) neg = argument p t := arg_scaled hp' t neg
  rw [he] at h
  have hh : 0<1-p := by grind
  have eq : mag p t neg*((1-p)*(1-p)) = delta p t neg*p :=
    rat_div_mul_cancel (Rat.ne_of_gt (rat_mul_pos hh hh))
  have ha := congrArg ofRat eq
  rw [embed_mul,embed_mul (delta p t neg)] at ha
  have hb := mul_le_left h (embed_nn (Rat.le_of_lt (rat_mul_pos hh hh)))
  have hc := mul_le_left (ofRat_le_ofRat.mpr (delta_le near).2) (embed_nn (Rat.le_of_lt hp))
  refine le_trans (mul_le_right hc s.nn) (le_trans ?_ hb)
  rw [← times_assoc (ofRat ((1-p)*(1-p))),times_comm (ofRat ((1-p)*(1-p))), ha]
  grind

end StepCost

end VariableTree.Analysis
