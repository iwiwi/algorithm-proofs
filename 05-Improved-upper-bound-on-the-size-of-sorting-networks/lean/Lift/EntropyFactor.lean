module

public import Lift.TwoEnds

/-! # Bounding the entropy conversion factor at all child densities -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Scales

open Strip

variable {w : Units} {p q f b l h v r : Rat} {D k₀ k₁ k y : QReal}

private theorem relative (a : Genuine w) (hp : 0<p) (hp' : p≤1/2)
    (hq : 0<q) (hq' : q≤1/2) (hv : 0<v) (ev : q=p*v)
    (hf : 0<f) (hb : 0<b) (hr : 0<r)
    (hc : b*(1-q)≤1-p) (hx : ofRat r*(ofRat v*w.P p)<ofRat f*w.P q) :
    ln r + alpha*ln b + (1-alpha)*ln v ≤ ln f := by
  have h₀ := ((rational_log hr).mul
    ((rational_log hv).mul (a.log p hp hp'))).lt ((rational_log hf).mul (a.log q hq hq')) hx
  have hn : 0<1-p := by grind
  have hu : 0<1-q := by grind
  have h₁ := mul_le_left (ln_mono (rat_mul_pos hb hu) hc) alpha_bounds.1
  have h₂ : ln q=ln p+ln v := by rw [ev,ln_mul hp hv]
  rw [X,X,ln_mul hp hn,ln_mul hq hu,h₂] at h₀
  rw [ln_mul hb hu] at h₁
  grind

private theorem translate (c : Coordinate p y k) (hp : 0<p)
    (hq : 0<q) (hv : 0<v) (ev : q=p*v) :
    (1+k*(bar q-bar p-ln v))*(ofRat v*HRat p)=HRat q := by
  have h₁ := c.second
  have h₂ := H_eq hp
  have h₃ : ln q = ln p+ln v := by rw [ev,ln_mul hp hv]
  have h₄ : ofRat q = ofRat p*ofRat v := by rw [ev,embed_mul]
  rw [H_eq hq,h₃,h₄]
  have := congrArg (fun x => (bar q-bar p-ln v)*ofRat v*x) h₁
  have := congrArg (fun x => ofRat v*x) h₂
  grind

/-- Strictly positive test for the quantity F. f is a rational
lower estimate, b bounds the ratio of the two complements, D bounds
their normalized entropy difference. l,h enclose the minority ratio.
Only two endpoints and the two bounds on k enter the scale test. -/
theorem lower (a : Genuine w) (c : Coordinate p y k)
    (hp : 0<p) (hp' : p≤1/2) (hq : 0<q) (hq' : q≤1/2)
    (ev : q=p*v) (hf : 0<f) (hb : 0<b) (hc : b*(1-q)≤1-p)
    (hd : D≤bar q-bar p)
    (hl : k₀≤k) (hh : k≤k₁) (h₀ : 0<l) (ha : l≤v) (hj : v≤h)
    (e₀ : End f b l D k₀ k₁) (e₁ : End f b h D k₀ k₁) :
    ofRat f*w.D q≤w.D p := by
  have hv : 0<v := by grind
  let u := 1+k*(bar q-bar p-ln v)
  have hu : u*(ofRat v*HRat p)=HRat q := translate c hp hq hv ev
  have ht := Hpos hp hp'
  have ht' := Hpos hq hq'
  have hu' : 0<u := by
    intro e
    have h₁ := mul_le_right e
      (show 0≤ofRat v*HRat p by have := prod_pos (embed_pos hv) ht;grind)
    exact ht' (by grind)
  have hg : ofRat f*w.P q ≤ u*(ofRat v*w.P p) := by
    apply dense_le (prod_pos (embed_pos hv) (Ppos w hp hp')) hu'
    intro r hr hr'
    have h₁ := two_ends e₀ e₁ hl hh h₀ ha hj hr (relative a hp hp' hq hq' hv ev hf hb hr hc hr')
    have h₂ := mul_le_left hd (show 0≤k by have := c.kp;grind)
    unfold u
    grind
  rw [← w.eq p (Rat.le_of_lt hp) hp',← w.eq q (Rat.le_of_lt hq) hq'] at hg
  apply cancel _ ht'
  have := congrArg (fun x => w.D p*x) hu
  grind

/-- Upper test for twice the weight before multiplying by a history
factor. It uses the unfolded density ratio in the upper bound. -/
theorem upper (a : Genuine w) (hp : 0<p) (hp' : p≤1/2)
    (hq : 0<q) (hq' : q≤1/2) (hf : 0<f) (hb : 0<b)
    (hc : X q≤b*X p) (he : alpha*ln b≤ln f) :
    w.P q≤ofRat f*w.P p := by
  have hz := mul_le_left (ln_mono (Xpos hq hq') hc) alpha_bounds.1
  rw [ln_mul hb (Xpos hp hp')] at hz
  exact (a.log _ hq hq').mono ((rational_log hf).mul (a.log _ hp hp')) (by grind)

end Scales

end VariableTree.Analysis
