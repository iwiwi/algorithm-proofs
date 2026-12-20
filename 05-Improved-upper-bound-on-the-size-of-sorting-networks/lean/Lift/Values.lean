module

public import Lift.Exchange

/-! # A normalized value bound and the charge at the ends -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Strip

variable {R : Nat} {w : Units} {T : Family} {p d : Rat} {h : History} {A : Plane}
  {invH u : QReal} {B C : Offer}

private theorem energy (e : Exchange w T h p d A invH u B C)
    (hp : 0≤p) (hp' : p≤1/2) :
    ofRat h.rate*(B.scaled (p-d) w).a+ofRat h.reflect.rate*(C.scaled (p+d) w).a+
        debitUnit w p u * charge p d ≤
    2*((convert w p A).a+(convert w p A).g*ofRat d+(convert w p A).b*IRat p d) := by
  have hf : w.P p*invH=w.D p := by
    rw [← w.eq p hp hp',times_assoc,times_comm (HRat p),e.inverse];grind
  have hv := mul_le_left e.value (w.nn hp hp')
  have hl := child_value e.left
  have hr := child_value e.right
  have hu := debit_identity w p u
  apply cancel_q rho_pos
  simp only [convert,fold_zero hp']
  rw [dist,dist,← times_assoc,rate_identity,
      ← times_assoc rhoQ (ofRat h.reflect.rate), rate_identity,
      ← times_assoc rhoQ (debitUnit w p u),hu,← hl,← hr,← hf]
  grind

theorem values (e : Exchange w T h p d A invH u B C) (hr : 512≤R)
    (hp : 0≤p) (hp' : p≤1/2) (he : eta R ≤ p) :
    ofRat h.rate*(B.scaled (p-d) w).a+ofRat h.reflect.rate*(C.scaled (p+d) w).a+
        debitUnit w p u * reserve R p d ≤
    2*((convert w p A).a+(convert w p A).g*ofRat d+(convert w p A).b*IRat p d)+
      ofRat (tolerance R) := by
  have h₁ := energy e hp hp'
  have h₂ := debit_bound w hr hp hp' he e.cap
  rw [tiny_eq, show reserve R p d=charge p d+2*ofRat (eta R) by unfold reserve charge;grind]
  grind

private theorem normalized (r : Rows T) (e : Exchange w T h p d A invH u B C)
    (hr : 512≤R) (hp : 0<p) (hp' : p≤1/2) (he : eta R≤p)
    (ha : T h p A) (hd : 0≤d) (hd' : d≤p) :
    Covered R w T h p d (convert w p A) := by
  have hn := (r.range h p hp hp' A ha).1
  have h₀ := resources e.left hn e.nn hp' (by grind) (by grind)
    (rat_div_nonneg hd (by grind)) ((rat_div_le_iff (by grind)).mpr (by grind))
  have h₁ := resources e.right hn e.nn hp' (by grind) (by grind)
    (rat_div_nonneg hd hp) ((rat_div_le_iff hp).mpr (by grind))
  have hc : w.D p*(component A false)=(convert w p A).l := by
    rw [convert,fold_zero hp'];rfl
  have hc' : w.D p*(component A true)=(convert w p A).r := by
    rw [convert,fold_zero hp'];rfl
  rw [hc] at h₀
  rw [hc'] at h₁
  exact ⟨B.scaled _ w,C.scaled _ w,debitUnit w p u,
    r.scale w (by grind) (by grind) e.left.rows, r.scale w (by grind) (by grind) e.right.rows,
    debit_nn w (Rat.le_of_lt hp) hp' e.nn, h₀,h₁,values e hr (Rat.le_of_lt hp) hp' he⟩

private theorem flat_edge {k a : QReal} {r z : Rat}
    (hb : 0≤A.b) (hk : 0≤k) (hz : 0≤z) :
    Edge A (flat a) r z k 0 0 0 := by
  have h := mul_nn hk (embed_nn (rat_div_nonneg hz (by grind : 0<2*(1+z))))
  unfold Edge flat piece;grind

theorem negligible (r : Rows T) (hr : 512≤R)
    (hp : 0≤p) (hp' : p≤1) (he : light p≤eta R)
    (ha : physical w T h p A) (hd : 0≤d) (hd' : d≤p) (hd'' : d≤1-p) :
    Covered R w T h p d A := by
  obtain ⟨h₀,h₁⟩ := fold_children hd hd' hd''
  obtain ⟨a,ha₀,hb⟩ := r.small_cost w h.lower h hr
    (show 0≤p-d by grind) (by grind) (by grind)
  obtain ⟨b,ha₁,hc⟩ := r.small_cost w h.upper h.reflect hr
    (show 0≤p+d by grind) (by grind) (by grind)
  obtain ⟨⟨hn,hg,hl,hr'⟩,hv⟩ := r.floor hp hp' ha
  have hq : 0 ≤ A.a := by
    have hv' := le_trans (embed_nn (fold_range hp hp').1) hv
    apply cancel_q (embed_pos (rat_natCast_pos (Nat.pow_pos (by decide : 0<2) (n:=43))))
    grind
  have hz : ∀ t, 0≤t → 0≤d/t := by
    intro t ht
    by_cases he : t=0
    · rw [he,div_eq_zero];grind
    exact rat_div_nonneg hd (by grind)
  refine ⟨_,_,0,.single hb,.single hc,le_refl _,flat_edge hn hl (hz _ (by grind)),
    flat_edge hn hr' (hz _ hp),?_⟩
  have := mul_nn hg (embed_nn hd)
  have := mul_nn hn (split_nn hd hd' hd'')
  rw [tiny_eq]
  simp only [flat];grind

theorem standard (g : Grid w T) (hr : 512≤R) (hp : 0<p) (hp' : p≤1/2)
    (ha : T h p A) (hd : 0≤d) (hd' : d≤p) :
    Covered R w T h p d (convert w p A) := by
  by_cases he : eta R≤p
  · obtain ⟨_,_,_,_,e⟩ := g.check _ _ hp hp' _ ha d hd hd'
    exact normalized g.toRows e hr hp hp' he ha hd hd'
  · exact negligible g.toRows hr (Rat.le_of_lt hp) (by grind)
      (by rw [fold_zero hp'];grind) ⟨_,.direct hp hp' ha,rfl⟩ hd hd' (by grind)

end Strip

end VariableTree.Analysis
