module

public import Lift.Sheet

/-! # The reciprocal of entropy at positive density -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Sweep

private theorem invert {a b t e : Rat} (ht : 0<t) (he : 0<e)
    (ha : t≤a) (hb : t≤b) (h : (a-b).abs<e*(t*t)) :
    (a⁻¹-b⁻¹).abs < e := by
  have hp : 0<a := by grind
  have hq : 0<b := by grind
  have he₁ := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt ht)
  have he₂ := Rat.mul_le_mul_of_nonneg_left hb (Rat.le_of_lt hp)
  have he₃ := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans he₁ he₂) (Rat.le_of_lt he)
  have ha₁ := Rat.inv_mul_cancel _ (Rat.ne_of_gt hp)
  have hb₁ := Rat.inv_mul_cancel _ (Rat.ne_of_gt hq)
  have he₄ : (a⁻¹-b⁻¹)*(a*b)=b-a := by grind
  have h₀ := Rat.le_of_lt (rat_mul_pos hp hq)
  rw [rat_abs_lt_iff] at h ⊢
  constructor <;> apply Rat.lt_of_mul_lt_mul_right _ h₀ <;> grind

theorem reciprocal {t : Rat} (ht : 0<t) (x : QReal) (hx : ofRat (2*t) ≤ x) :
    ∃ y : QReal, y*x=1 ∧ 0≤y := by
  revert hx
  refine Quot.inductionOn x fun a => ?_
  intro hx
  change CSeq.Le (CSeq.const (2*t)) a at hx
  obtain ⟨N,hN⟩ := hx t ht
  have low (n : Nat) (hn : N≤n) : t≤a.seq n := by
    have h : 2*t≤a.seq n+t := hN n hn
    grind
  let b : CSeq := ⟨fun n => (a.seq n)⁻¹,by
    intro e he
    obtain ⟨K,hK⟩ := a.cauchy _ (rat_mul_pos he (rat_mul_pos ht ht))
    exact ⟨max N K, fun i j hi hj =>
      invert ht he (low i (by omega)) (low j (by omega)) (hK i j (by omega) (by omega))⟩⟩
  refine ⟨mk b,?_,?_⟩
  · change mk (product b a) = mk (CSeq.const 1)
    apply Quot.sound
    intro e he
    refine ⟨N,fun i hi => ?_⟩
    change ((a.seq i)⁻¹*a.seq i-1).abs < e
    have := low i hi
    rw [Rat.inv_mul_cancel _ (by grind),show (1:Rat)-1=0 by grind,rat_abs_zero]
    exact he
  · change CSeq.Le (CSeq.const 0) b
    intro e he
    refine ⟨N,fun i hi => ?_⟩
    change 0≤(a.seq i)⁻¹+e
    have := low i hi
    have := rat_inv_pos (show 0<a.seq i by grind)
    grind

theorem entropy_inverse {p : Rat} (hp : 0<p) (hp' : p≤1/2) :
    ∃ y : QReal, y*HRat p=1 ∧ 0≤y := by
  have h := Strip.entropy_floor (Rat.le_of_lt hp) hp'
  refine reciprocal (rat_div_pos hp (show (0:Rat)<4 by decide)) _ ?_
  have h₀ : 2*ofRat (2*(p/4))=ofRat p := by
    rw [← embed_two,← embed_mul]
    exact congrArg ofRat (by have := rat_div_mul_cancel (a:=p) (by decide : (4:Rat)≠0);grind)
  grind

variable {w : Strip.Units} {c : Sheet} {h : History} {p d : Rat}
  {i : Idx} {j : Split} {x : Test (c.b i)}

theorem AtPoint.trial (a : AtPoint w c h i x p d j) (hp : 0<p) (hp' : p≤1/2) :
    Nonempty (StepCost.Trial w c.family h p d (c.row h p i j)) := by
  obtain ⟨y,hy,hy'⟩ := entropy_inverse hp hp'
  exact ⟨⟨y,hy,hy',ofRat x.u,embed_nn x.nonnegative,ofRat_le_ofRat.mpr x.upper,
    ofRat x.a,ofRat x.i,ofRat x.fee,a.bounds,a.B,a.C,ofRat x.L,ofRat x.R,
    a.left,a.right,x.comparison a.parent⟩⟩

end Sweep

end VariableTree.Analysis
