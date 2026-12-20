module

public import Lift.Grid

/-! # Bounds and convex mixtures in the physical units -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Strip

variable {w : Units} {T : Family} {p d : Rat} {h : History} {A : Plane}

theorem flat_nn (a : QReal) : (flat a).positive :=
  ⟨le_refl _,le_refl _,le_refl _,le_refl _⟩

theorem Rows.pos (r : Rows T) (ha : Facing T h p A) : A.positive := by
  cases ha with
  | constant _ => exact flat_nn _
  | direct hp hq ht => exact (r.range _ _ hp hq _ ht).1
  | reverse hp hq ht => exact pos_flip (r.range _ _ hp hq _ ht).1

theorem Rows.mix (r : Rows T) (ha : Mixture T h p A) : A.positive := by
  induction ha with
  | one hf => exact r.pos hf
  | @mix A B v hv hv' _ _ ha hb =>
    have hn : ∀ {x y : QReal}, 0≤x → 0≤y → 0≤v*x+(1-v)*y := by
      intro x y hx hy
      have := mul_nn hv hx
      have := mul_nn (show 0≤1-v by grind) hy
      grind
    exact ⟨hn ha.1 hb.1,hn ha.2.1 hb.2.1,hn ha.2.2.1 hb.2.2.1,hn ha.2.2.2 hb.2.2.2⟩

theorem convert_pos (w : Units) (hp : 0≤p) (hq : p≤1) (ha : A.positive) :
    (convert w p A).positive := by
  obtain ⟨hl,hr⟩ := fold_range hp hq
  have hd := w.dpos _ hl hr
  exact ⟨mul_nn hd ha.1,mul_nn hd (mul_nn (ln_nonneg (by decide)) ha.2.1),
    mul_nn hd ha.2.2.1,mul_nn hd ha.2.2.2⟩

theorem Rows.floor (r : Rows T) (hp : 0≤p) (hq : p≤1)
    (ha : physical w T h p A) :
    A.positive ∧ ofRat (light p) ≤ ofRat ((2^43:Nat):Rat)*A.a := by
  obtain ⟨B,hb,rfl⟩ := ha
  refine ⟨convert_pos w hp hq (r.pos hb),?_⟩
  obtain ⟨hl,hr⟩ := fold_range hp hq
  have hh : light p=0 ∧ B.a=0 ∨ 1≤ofRat ((2^42:Nat):Rat)*B.a := by
    cases hb with
    | constant h => left; refine ⟨?_,rfl⟩;unfold light;split <;> grind
    | direct h h' ht => exact .inr (r.range _ _ h h' _ ht).2
    | reverse h h' ht => exact .inr (r.range _ _ h h' _ ht).2
  simp only [convert]
  rcases hh with ⟨hz,hb⟩|hc
  · rw [hb,hz,embed_zero];grind
  have hv := mul_le_left hc (w.nn hl hr)
  have hh := w.lower _ hl hr
  have he : ofRat ((2^43:Nat):Rat)=2*ofRat ((2^42:Nat):Rat) := by
    rw [← embed_two,← embed_mul]
    exact congrArg ofRat (by decide +kernel)
  rw [he];grind

theorem Rows.free (r : Rows T) (w : Units) (h : History) (hp : 0≤p) (hq : p≤1) :
    ∃ a, a ≤ 8 ∧ a ≤ 8*w.P (light p) ∧ physical w T h p (flat a) := by
  have ht : ∃ a, a≤8 ∧ Facing T h p (flat a) := by
    by_cases hz : p=0 ∨ p=1
    · exact ⟨0,by grind,.constant hz⟩
    by_cases hm : p≤1/2
    · obtain ⟨a,ha,ha'⟩ := r.zero h p (by grind) hm
      exact ⟨a,ha,.direct (by grind) hm ha'⟩
    · obtain ⟨a,ha,ha'⟩ := r.zero h.reflect (1-p) (by grind) (by grind)
      exact ⟨a,ha,.reverse (by grind) (by grind) ha'⟩
  obtain ⟨a,ha,hf⟩ := ht
  obtain ⟨hl,hr⟩ := fold_range hp hq
  have := mul_le_left ha (w.nn hl hr)
  have := w.unit hl hr
  exact ⟨w.P (light p)*a,by grind,by grind,_,hf,(convert_flat _ _ _).symm⟩

theorem Rows.scale (r : Rows T) (w : Units) (hp : 0≤p) (hq : p≤1)
    {o : Offer} (hm : Mixture T h p o.row) : Hull (physical w T) h p (o.scaled p w) := by
  have hl := lift_mix w hm
  unfold Offer.scaled
  split
  · exact .cap hl (convert_pos w hp hq (r.mix hm))
  · exact hl

theorem rate_limit (h : History) : ofRat h.rate ≤ 2 := by
  apply ofRat_le_ofRat.mpr (show h.rate ≤ 2 by cases h <;> decide +kernel)

theorem Rows.small_cost (r : Rows T) (w : Units) (h i : History)
    {R : Nat} (hr : 512≤R) (hp : 0≤p) (hq : p≤1) (hu : light p≤2*eta R) :
    ∃ a, ofRat i.rate*a ≤ 32*ofRat (tiny R) ∧ physical w T h p (flat a) := by
  obtain ⟨a,_,ha,ht⟩ := r.free w h hp hq
  obtain ⟨hl,hu'⟩ := fold_range hp hq
  have hu₀ := w.small hr hl hu' hu
  have h₁ := mul_le_left (show a≤16*ofRat (tiny R) by grind) (embed_nn (Rat.le_of_lt i.positive))
  have h₂ := mul_le_right (rate_limit i) (embed_nn (Rat.le_of_lt (tiny_pos R)))
  exact ⟨a,by grind,ht⟩

end Strip

end VariableTree.Analysis
