module

public import Lift.Round

/-! # From two-variable tables to an integer price function -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

variable {R n M d m j t a b : Nat} {T : Family} {h : History} {p δ : Rat} {x y z : Point}

theorem weighted_ceiling (hc : Tables R T) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ p) (hd'' : δ ≤ 1-p)
    (hb : Budget R p δ x y z) (h : History) :
    ofRat h.rate * ofRat (rounded T R h.lower (p-δ) y) +
    ofRat h.reflect.rate * ofRat (rounded T R h.upper (p+δ) z) ≤
    2*ofRat (rounded T R h p x) + 32 := by
  obtain ⟨A,ha,hu⟩ := (rounded_spec hc hp hp' h x).1
  obtain ⟨B,C,u,hl,hr,ht⟩ := hc.step h p hp hp' A ha δ hd hd' hd''
  have hv := contract ht (hc.floor h p hp hp' A ha).1 hb
  have h₀ := ceiling_hull hc (by grind) (by grind) hb.lo hl
  have h₁ := ceiling_hull hc (by grind) (by grind) hb.hi hr
  have h₂ := mul_le_left h₀ (embed_nn (Rat.le_of_lt h.positive))
  have h₃ := mul_le_left h₁ (embed_nn (Rat.le_of_lt h.reflect.positive))
  have h₄ := mul_le_left hv (scale_nn R)
  have h₅ : ofRat (scale R)*ofRat (tolerance R)=8 := red_scale (scale_positive R) 8
  have h₆ : ofRat h.rate+ofRat h.reflect.rate ≤ 4 := by
    rw [← ofRat_add]
    exact ofRat_le_ofRat.mpr (show h.rate+h.reflect.rate≤4 by cases h <;> decide +kernel)
  rw [dist,dist,h₅] at h₄
  grind

noncomputable def coins (T : Family) (R : Nat) (h : History) (n : Nat) (s : Stat) (t : Nat) :=
  n * rounded T R h (fraction s.ones n) (coords n s t)

theorem coin_bounds (hc : Tables R T) (hn : 0<n) (h : History) (s : Stat) (hs : s.ones≤n) (t : Nat) :
    min s.ones (n-s.ones) * scale R ≤ 2^43 * coins T R h n s t ∧
    coins T R h n s t ≤ 9 * scale R * n := by
  have hp := ratio hs
  obtain ⟨⟨A,ha,ht⟩,hb,_⟩ := rounded_spec hc hp.nn hp.le h (coords n s t)
  constructor
  · obtain ⟨hx,hl⟩ := hc.floor h _ hp.nn hp.le A ha
    have hv := le_trans hl (mul_le_left (plane_nn (coords_nn hn s t) hx)
      (embed_nn (rat_natCast_nonneg _)))
    have hw := mul_le_left hv (scale_nn R)
    have ht' := mul_le_left ht (embed_nn (rat_natCast_nonneg (2^43)))
    have hu : ofRat (light (fraction s.ones n))*ofRat (scale R) ≤
        ofRat ((2^43:Nat):Rat)*ofRat (rounded T R h (fraction s.ones n) (coords n s t)) := by grind
    have hc' := mul_le_left hu (embed_nn (rat_natCast_nonneg n))
    have he : ofRat n * ofRat (light (fraction s.ones n)) =
        ofRat ((min s.ones (n-s.ones):Nat):Rat) := by rw [← embed_mul,light_frac hn hs]
    rw [← times_assoc,he] at hc'
    apply Rat.natCast_le_natCast.mp
    apply ofRat_le_ofRat.mp
    rw [coins,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,embed_mul,embed_mul,embed_mul]
    grind
  · rw [coins,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_trans hb (Nat.mul_le_mul_right _ (by decide)))

theorem coin_step (hc : Tables R T) (hm : 0<M) (h : History) (s v : Stat) (a b : Nat)
    (hv : Legal M (s.ones+v.ones) s.ones)
    (hb : Budget R (fraction (s.ones+v.ones) (2*M)) (fraction (v.ones-s.ones) (2*M))
      (coords (2*M) (s.join v) t) (coords M s a) (coords M v b)) :
    h.rate*coins T R h.lower M s a + h.reflect.rate*coins T R h.upper M v b ≤
    (coins T R h (2*M) (s.join v) t:Rat) + 16*(2*(M:Rat)) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := pop_bounds hm hv
  have ht := weighted_ceiling hc h₀ h₁ h₂ h₃ h₄ hb h
  rw [← h₅, ← h₆] at ht
  have hx := mul_le_left ht (embed_nn (rat_natCast_nonneg M))
  apply ofRat_le_ofRat.mp
  simp only [coins,Rat.natCast_mul,Rat.natCast_ofNat,embed_mul,ofRat_add,embed_two]
  have he : (s.join v).ones = s.ones+v.ones := rfl
  have ho : ofRat 16 = 16 := rfl
  rw [he,ho];grind

noncomputable def published (T : Family) (R : Nat) : Value :=
  fun k h s t => coins T R h (width k (bottom R)) s t

theorem prices_of_tables (hr : 512≤R) (hc : Tables R T) : LocalPrices scalar R := by
  have hm : 0<bottom R := Nat.pow_pos (by decide)
  refine ⟨published T R,?_,?_⟩
  · intro k _ h s hs _ _ _ t _
    exact coin_bounds hc (width_pos hm) h s hs t
  · intro d j _ hj hd p _ q _ a _ b _ _ _ _ ht h
    have hf := test_ok ht
    have hv : Legal (width (d+j) (bottom R)) ((stat p).ones+(stat q).ones) (stat p).ones := by
      rw [ones_eq,ones_eq];exact hf.2.2
    exact coin_step hc (width_pos hm) h (stat p) (stat q) a b hv
      (test_budget hr rfl hd hj ht)

open ReserveLiftRate SubQuadraticSort

theorem upper_of_tables (h : ∃ T, Tables R0 T) :
    ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ∃ net : List (Nat × Nat),
      IsSortingNet n net ∧
      ∀ m : Nat, n ≤ 2^m → 100*net.length ≤ 667*n*m + C*n := by
  obtain ⟨T,hc⟩ := h
  exact upper_of_scalar (prices_of_tables (by have := R0_ge_const;omega) hc)


universe u

/-- The only external hypothesis is the existence of price planes
satisfying the two-variable inequalities in Section 5 and Appendix B.
The same list must work for all linearly ordered input types. -/
theorem all_widths (h : ∃ T, Tables R0 T) :
    ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ∃ g : List (Nat × Nat),
      (∀ p ∈ g, p.1 < p.2 ∧ p.2 < n) ∧
      (∀ m : Nat, n ≤ 2^m → 100*g.length ≤ 667*n*m + C*n) ∧
      ∀ (β : Type u) [LE β] [Std.IsLinearOrder β] (x : Nat → β),
        ∀ i j, i ≤ j → j < n → Ordered.run g x i ≤ Ordered.run g x j := by
  obtain ⟨T,hc⟩ := h
  exact Ordered.all_widths (prices_of_tables (by have := R0_ge_const;omega) hc)

end VariableTree.Analysis
