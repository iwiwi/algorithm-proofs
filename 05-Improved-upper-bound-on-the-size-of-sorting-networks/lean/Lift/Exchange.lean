module

public import Lift.Rows

/-! # Conversion of the four marginal prices -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Strip

variable {w : Units} {T : Family} {p q d z m : Rat} {h : History} {A : Plane}
  {u : QReal} {o : Offer} {s : Bool}

theorem rho_pos : 0<rhoQ := embed_pos (by decide +kernel)
theorem rho_nn : 0≤rhoQ := embed_nn (by decide +kernel)

theorem rate_identity (h : History) : rhoQ * ofRat h.rate = ofRat h.weight := by
  rw [rhoQ,← embed_mul]
  congr 1
  cases h <;> decide +kernel

def debitUnit (w : Units) (p : Rat) (u : QReal) :=
  ofRat (History.rho⁻¹)*w.D p*u

theorem debit_identity (w : Units) (p : Rat) (u : QReal) :
    rhoQ*debitUnit w p u=w.D p*u := by
  have he : rhoQ * ofRat (History.rho⁻¹)=1 := by
    rw [rhoQ,← embed_mul,← embed_one]
    exact congrArg ofRat (by decide +kernel)
  unfold debitUnit
  grind

theorem debit_nn (w : Units) (hp : 0≤p) (hp' : p≤1/2) (hu : 0≤u) :
    0≤debitUnit w p u :=
  mul_nn (mul_nn (embed_nn (by decide +kernel)) (w.dpos p hp hp')) hu

theorem debit_bound (w : Units) {R : Nat} (hr : 512≤R) (hp : 0≤p) (hp' : p≤1/2)
    (he : eta R ≤ p) (hu : u≤9) :
    2 * debitUnit w p u * ofRat (eta R) ≤ 64*ofRat (tiny R) := by
  have h₁ := w.charge hr hp hp' he
  have h₂ := mul_le_left hu (mul_nn (w.dpos p hp hp') (embed_nn (Rat.le_of_lt (eta_pos R))))
  have ht := embed_nn (Rat.le_of_lt (tiny_pos R))
  have h₃ := mul_le_right (show 48≤64*rhoQ by
    rw [rhoQ,← show ofRat 64=64 from rfl,← embed_mul,← show ofRat 48=48 from rfl]
    exact ofRat_le_ofRat.mpr (by decide +kernel)) ht
  apply cancel_q rho_pos
  rw [show rhoQ*(2*debitUnit w p u * ofRat (eta R))=
    2*(rhoQ*debitUnit w p u)*ofRat (eta R) by grind,debit_identity]
  grind

theorem child_value (e : Quote w T p A u s h m q z o) :
    2*w.P p*o.cost m=ofRat m*(o.scaled q w).a := by
  have hw := e.weight
  have hf := e.fee
  rw [Offer.cost,show 2*w.P p*(ofRat m*o.weight*(o.row.a+o.premium))=
       ofRat m*((2*o.weight*w.P p)*(o.row.a+o.premium)) by grind,hw,dist,hf]
  unfold Offer.scaled Offer.charge
  split <;> simp only [convert,Plane.cap] <;> grind

private theorem physical_b (o : Offer) (q : Rat) (w : Units) :
    (o.scaled q w).b=w.D (light q)*o.used.b := by
  unfold Offer.scaled Offer.used
  split <;> rfl

private theorem physical_g (o : Offer) (q : Rat) (w : Units) :
    (o.scaled q w).g=w.D (light q)*(ln 2*o.used.g) := by
  unfold Offer.scaled Offer.used
  split <;> simp only [Plane.cap,convert] <;> grind

private theorem physical_k (o : Offer) (q : Rat) (w : Units) (side : Bool) :
    component (o.scaled q w) side=w.D (light q)*component o.used side := by
  unfold Offer.scaled Offer.used
  split <;> cases side <;> simp [component,Plane.cap,convert] <;> grind

theorem k_nn (ha : A.positive) (s : Bool) : 0≤component A s := by
  cases s
  · exact ha.2.2.1
  · exact ha.2.2.2

private theorem spend {x y : QReal} (e : Quote w T p A u s h m q z o)
    (hq : 0≤q) (hq' : q≤1) (hy : 0≤y) (hx : ofRat m*x≤o.F*y) :
    ofRat m * (w.D (light q)*x) ≤ w.D p*y := by
  obtain ⟨hl,hr⟩ := fold_range hq hq'
  have h₁ := mul_le_left hx (w.dpos _ hl hr)
  have h₂ := mul_le_right e.exchange hy
  grind

theorem resources {i : History} (e : Quote w T p A u s h i.weight q z o)
    (ha : A.positive) (hu : 0≤u) (hp : p≤1/2)
    (hq : 0≤q) (hq' : q≤1) (hz : 0≤z) (hz' : z≤1) :
    Edge (convert w p A) (o.scaled q w) i.rate z
      (w.D p*component A s) (debitUnit w p u)
      (component (o.scaled q w) s) (component (o.scaled q w) (!s)) := by
  have hb := mul_nn rho_nn ha.1
  have hg : 0 ≤ ln (bend z) := by
    apply ln_nonneg
    have := Rat.mul_nonneg hz (show 0≤1+(1-z)/8 by grind)
    unfold bend;grind
  have hv : 0≤ofRat (piece z) := embed_nn (rat_div_nonneg hz (by grind))
  have hs : 0≤ofRat (shape z) :=
    embed_nn (rat_div_nonneg (by grind) (by have := rat_mul_pos (show 0<1+z by grind) (show 0<1+z by grind);grind))
  have hk := mul_nn (mul_nn rho_nn (k_nn ha s)) hv
  have hg₀ := mul_nn hu hg
  have h₁ := spend e hq hq' (by grind) e.b
  have h₂ := spend e hq hq' (by grind) e.g
  have h₃ := spend e hq hq' (mul_nn hu (embed_nn hz)) e.same
  have h₄ := spend e hq hq' (mul_nn hu hs) e.other
  rw [Edge,physical_b,physical_g,physical_k,physical_k]
  simp only [convert,fold_zero hp]
  refine ⟨?_,?_,?_,?_⟩ <;> apply cancel_q rho_pos <;>
    rw [← times_assoc,rate_identity] <;>
    have hu' := debit_identity w p u <;> grind

end Strip

end VariableTree.Analysis
