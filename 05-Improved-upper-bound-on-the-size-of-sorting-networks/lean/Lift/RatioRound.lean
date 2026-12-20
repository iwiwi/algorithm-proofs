module

public import Lift.Ratio

/-! # Directed integer rounding of the small-argument series -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace SmallRatio

/-- The two enclosures of the current power and the accumulated integer.
The scale U is the same for the argument and the output. -/
structure Eval where
  lo : Nat
  hi : Nat
  sum : Int

def ceilQuot (x d : Nat) := (x+d-1)/d

def takeUpper (neg : Bool) (j : Nat) : Bool := (!neg && j%2 == 0)

def advance (a U : Nat) (neg : Bool) (j : Nat) (s : Eval) : Eval :=
  let d := j*(j+1)
  let b := if takeUpper neg j then -(ceilQuot s.hi d : Int) else (s.lo/d : Nat)
  ⟨s.lo*a/U, ceilQuot (s.hi*a) U, s.sum + b⟩

def evaluate (a U : Nat) (neg : Bool) : Nat → Eval
  | 0 => ⟨a,a,0⟩
  | j+1 => advance a U neg (j+1) (evaluate a U neg j)

def integerBound (a U : Nat) (neg : Bool) := max (0 : Int) (evaluate a U neg 8).sum

private def partialSum (t : Rat) (neg : Bool) : Nat → Rat
  | 0 => 0
  | j+1 =>
    let i := j+1
    let term := t^i/((i*(i+1):Nat):Rat)
    partialSum t neg j + (if takeUpper neg i then -term else term)

private theorem roundDown (x d : Nat) :
    ((x/d : Nat):Rat) * d ≤ (x:Rat) := by
  rw [← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self x d)

private theorem roundUp (x : Nat) {d : Nat} (hd : 0<d) :
    (x:Rat) ≤ (ceilQuot x d:Rat) * d := by
  rw [← Rat.natCast_mul]
  apply Rat.natCast_le_natCast.mpr
  have := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((x+d-1)/d))
  unfold ceilQuot
  rw [Nat.succ_mul] at this
  omega

private theorem bounds (a U : Nat) (neg : Bool) (hu : 0<U)
    (t : Rat) (he : t*(U:Rat)=a) (j : Nat) :
    let s := evaluate a U neg j
    (s.lo:Rat) ≤ t^(j+1)*U ∧ t^(j+1)*U ≤ s.hi ∧
    (s.sum:Rat) ≤ partialSum t neg j * U := by
  have ha := rat_natCast_nonneg a
  have hu' := rat_natCast_pos hu
  induction j with
  | zero =>
    simp only [evaluate,partialSum]
    grind
  | succ j ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    let s := evaluate a U neg j
    let d := (j+1)*(j+2)
    have hd : 0<d := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hd' := rat_natCast_pos hd
    change (s.lo:Rat) ≤ _ at h₁
    change _ ≤ (s.hi:Rat) at h₂
    change (s.sum:Rat) ≤ _ at h₃
    have hw : t^(j+2)*U*U = t^(j+1)*U*a := by
      rw [Rat.pow_succ t (j+1),← he]; grind
    have h₄ : t^(j+1)/d*(d:Rat)=t^(j+1) := rat_div_mul_cancel (Rat.ne_of_gt hd')
    simp only [evaluate,advance,partialSum,Rat.intCast_add]
    refine ⟨?_,?_,?_⟩
    · apply Rat.le_of_mul_le_mul_right _ hu'
      have h := roundDown (s.lo*a) U
      rw [Rat.natCast_mul] at h
      exact Rat.le_trans h (hw ▸ Rat.mul_le_mul_of_nonneg_right h₁ ha)
    · apply Rat.le_of_mul_le_mul_right _ hu'
      have h := roundUp (s.hi*a) hu
      rw [Rat.natCast_mul] at h
      rw [hw]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h₂ ha) h
    · have hs : t^(j+1)/d*U*(d:Rat)=t^(j+1)*U := by
        rw [show t^(j+1)/d*U*(d:Rat)=t^(j+1)/d*(d:Rat)*U by grind,h₄]
      by_cases hcase : takeUpper neg (j+1) = true
      · have hv : t^(j+1)/d*U ≤ (ceilQuot s.hi d:Rat) := by
          apply Rat.le_of_mul_le_mul_right _ hd'
          rw [hs]
          exact Rat.le_trans h₂ (roundUp _ hd)
        rw [ite_eq_left hcase,ite_eq_left hcase,Rat.intCast_neg,Rat.intCast_natCast]
        unfold d s at hv
        grind
      · have hv : ((s.lo/d:Nat):Rat) ≤ t^(j+1)/d*U := by
          apply Rat.le_of_mul_le_mul_right _ hd'
          rw [hs]
          exact Rat.le_trans (roundDown _ _) h₁
        rw [ite_eq_right hcase,ite_eq_right hcase,Rat.intCast_natCast]
        unfold d s at hv
        grind



def signed (t : Rat) (neg : Bool) := if neg then -t else t

private theorem expansion (t : Rat) (neg : Bool) :
    t * partialSum t neg 8 = polynomial (signed t neg) := by
  cases neg <;> simp only [partialSum,takeUpper,signed,polynomial] <;> grind

def divergence (v : Rat) := ofRat (1+v)*ln (1+v) - ofRat v

theorem divergence_nn {v : Rat} (hv : -1<v) : 0≤divergence v := by
  have hp : 0<1+v := by grind
  have h := ln_le_sub_one (rat_inv_pos hp)
  rw [ln_inv hp] at h
  have hr := mul_le_left h (embed_nn (Rat.le_of_lt hp))
  have he : (1+v)*((1+v)⁻¹-1)= -v := by
    have := Rat.mul_inv_cancel (1+v) (Rat.ne_of_gt hp)
    grind
  rw [← embed_mul,he,ofRat_neg] at hr
  unfold divergence;grind

/-- The signed integer returned by the rounded recurrence underestimates
the small-argument ratio, in the same units as its argument. The product
form also covers zero. U is 2^55 in the implementation. -/
theorem rounded_bound (a U : Nat) (neg : Bool) (hu : 0<U) (ha : 128*a≤U) :
    let t := (a:Rat)/U
    ofRat ((integerBound a U neg : Rat)/U * t) ≤ divergence (signed t neg) := by
  let t := (a:Rat)/U
  have hp := rat_natCast_pos hu
  have he : t*(U:Rat)=a := rat_div_mul_cancel (Rat.ne_of_gt hp)
  have ht : 0≤t := rat_div_nonneg (rat_natCast_nonneg _) hp
  have hr : t≤1/128 := by
    have h : (128:Rat)*a≤U := by
      have := Rat.natCast_le_natCast.mpr ha
      rw [Rat.natCast_mul,Rat.natCast_ofNat] at this
      exact this
    apply Rat.le_of_mul_le_mul_right _ hp
    grind
  have hh : -1/128≤signed t neg ∧ signed t neg≤1/128 := by
    cases neg <;> simp only [signed] <;> grind
  change ofRat ((integerBound a U neg : Rat)/U * t) ≤ _
  unfold integerBound
  change _ ≤ divergence (signed t neg)
  by_cases hc : 0 ≤ (evaluate a U neg 8).sum
  · rw [Int.max_eq_right hc]
    apply le_trans _ (eight_terms hh.1 hh.2)
    apply ofRat_le_ofRat.mpr
    rw [← expansion, Rat.mul_comm]
    exact Rat.mul_le_mul_of_nonneg_left
      ((rat_div_le_iff hp).mpr (bounds a U neg hu t he 8).2.2) ht
  · rw [Int.max_eq_left (by omega),Rat.intCast_zero,show (0:Rat)/U*t=0 by simp [Rat.div_def],embed_zero]
    exact divergence_nn (by grind)

theorem zero_bound (U : Nat) (neg : Bool) : integerBound 0 U neg = 0 := by
  have h : ∀ j, evaluate 0 U neg j = ⟨0,0,0⟩ := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have h0 : ∀ n, ceilQuot 0 n=0 := by
        intro n
        cases n with
        | zero => rfl
        | succ k =>
          unfold ceilQuot
          rw [Nat.zero_add, Nat.add_sub_cancel]
          exact Nat.div_eq_of_lt (by omega)
      rw [evaluate,ih]
      simp [advance,h0]
  unfold integerBound
  rw [h]
  rfl



private theorem supporting {x y : Rat} (hx : -1 < x) (hy : -1≤y) :
    ofRat (1+y)*ln (1+x) - ofRat x ≤ divergence y := by
  have hp : 0 < 1+x := by grind
  by_cases hz : y = -1
  · unfold divergence
    rw [hz,show (1:Rat)+ -1 = 0 by grind,embed_zero,ofRat_neg,embed_one]
    have h := ofRat_le_ofRat.mpr (show (-1:Rat)≤x by grind)
    rw [ofRat_neg,embed_one] at h; grind
  have hq : 0 < 1+y := by grind
  have h := ln_le_sub_one (rat_div_pos hp hq)
  rw [ln_div hp hq] at h
  have hw := mul_le_left h (embed_nn (Rat.le_of_lt hq))
  have he : (1+y)*((1+x)/(1+y)-1)= x-y := by
    have h₁ : (1+x)/(1+y)*(1+y)=1+x := rat_div_mul_cancel (Rat.ne_of_gt hq)
    grind
  rw [← embed_mul,he,ofRat_sub] at hw
  unfold divergence; grind

/-- Convexity at the origin allows a lower bound obtained at a
smaller argument on either ray to be used at the true argument. -/
theorem ray {t T : Rat} (neg : Bool) (ht : 0 ≤ t) (hm : t ≤ T) (hT : T ≤ 1) :
    ofRat T * divergence (signed t neg) ≤ ofRat t * divergence (signed T neg) := by
  by_cases hh : t = T
  · rw [hh]; exact le_refl _
  let x := signed t neg
  let y := signed T neg
  have hx : -1<x := by unfold x signed; cases neg <;> grind
  have hy : -1≤y := by unfold y signed; cases neg <;> grind
  have h₁ := mul_le_left (supporting hx hy) (embed_nn ht)
  have h₂ := ln_le_sub_one (show 0 < 1+x by grind)
  rw [show 1+x-1=x by grind] at h₂
  have h₃ := mul_le_left h₂ (embed_nn (show 0≤T-t by grind))
  have he : ofRat t * ofRat y = ofRat T * ofRat x := by
    rw [← embed_mul,← embed_mul]
    unfold x y signed
    congr 1
    cases neg <;> grind
  change ofRat T * divergence x ≤ ofRat t * divergence y
  have h₄ : ofRat t * (ofRat (1+y)*ln (1+x)-ofRat x) =
      ofRat T*divergence x + ofRat (T-t)*(ofRat x-ln (1+x)) := by
    unfold divergence
    rw [ofRat_add,ofRat_add,ofRat_sub,embed_one]
    grind
  rw [h₄] at h₁
  grind



/-- The use made of the eight signed terms in the replay. T is the
true absolute value. The input a/U may be rounded down towards zero. -/
theorem lower_ratio (a U : Nat) (neg : Bool) (hu : 0<U) (ha : 128*a≤U)
    (T : Rat) (hm : (a:Rat)/U≤T) (hT : T ≤ 1) :
    ofRat ((integerBound a U neg : Rat)/U) * ofRat T ≤ divergence (signed T neg) := by
  have hp := rat_natCast_pos hu
  have ht : 0 ≤ (a:Rat)/U := rat_div_nonneg (rat_natCast_nonneg _) hp
  by_cases hz : a=0
  · subst a
    rw [zero_bound,Rat.intCast_zero,show (0:Rat)/U=0 by simp [Rat.div_def],embed_zero]
    have hy : -1≤signed T neg := by unfold signed; cases neg <;> grind
    have h := supporting (by decide : (-1:Rat)<0) hy
    rw [show (1:Rat)+0=1 by grind,ln_one,embed_zero] at h
    grind
  have h := rounded_bound a U neg hu ha
  dsimp only at h
  rw [embed_mul] at h
  have h₁ := mul_le_left h (embed_nn (Rat.le_trans ht hm))
  have h₂ := ray neg ht hm hT
  apply Classical.byContradiction
  intro hn
  have h₃ := mul_strict (show divergence (signed T neg) <
      ofRat ((integerBound a U neg : Rat)/U) * ofRat T from hn)
     (embed_pos (rat_div_pos (rat_natCast_pos (by omega : 0<a)) hp))
  apply h₃
  grind

end SmallRatio

end VariableTree.Analysis
