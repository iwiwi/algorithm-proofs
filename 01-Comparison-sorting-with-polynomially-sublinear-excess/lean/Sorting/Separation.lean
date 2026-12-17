module

public import Sorting.Block

@[expose] public section

/-!
# The two-variable separation lemma

Success keeps the projections, which are now disjoint. At the stopping
threshold the tree is also allowed to forget the relation, paying at most
one extra bit in the accounting. The output pays for a small positive
exponential moment in the number of blocks, uniformly on every branch.
-/

namespace Sorting.Box
noncomputable section

def ratio : ℝ := 1 + 1/12

theorem ratio_gt : 1 < ratio := by norm_num [ratio]
theorem ratio_pos : 0 < ratio := zero_lt_one.trans ratio_gt

theorem log_ratio : 1/13 ≤ Real.log ratio := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ratio_pos)
  rw [Real.log_inv] at h
  norm_num [ratio] at h ⊢
  linarith

def fuel (q : ℝ) : ℕ := ⌈Real.logb ratio (max 1 (1/q))⌉₊

theorem fuel_enough {q : ℝ} (hq : 0 < q) : 1/10 ≤ q*ratio^fuel q := by
  have h₁ : Real.logb ratio (max 1 (1/q)) ≤ (fuel q:ℝ) := Nat.le_ceil _
  have h₂ := (Real.logb_le_iff_le_rpow ratio_gt (by positivity : 0 < max 1 (1/q))).mp h₁
  rw [Real.rpow_natCast] at h₂
  have h₃ := (div_le_iff₀ hq).mp ((le_max_right _ _).trans h₂)
  linarith

theorem fuel_bound {q : ℝ} (hq : 0 < q) :
    (fuel q:ℝ) ≤ 13 * (1 + max 0 (lg (1/q))) := by
  let a := max 1 (1/q)
  have ha : 1 ≤ a := le_max_left _ _
  have hh := Nat.ceil_lt_add_one (Real.logb_nonneg ratio_gt ha)
  change (fuel q:ℝ) < Real.logb ratio a + 1 at hh
  have hl : lg a = max 0 (lg (1/q)) := by
    rcases le_total 1 (1/q) with h|h
    · simp only [a,max_eq_right h,max_eq_right (lg_nonneg h)]
    · rw [show a = 1 from max_eq_left h,max_eq_left (show lg (1/q) ≤ 0 from Real.logb_nonpos
        (by norm_num : (1:ℝ)<2) (by positivity) h)]
      simp [lg]
  have h : Real.logb ratio a ≤ 13 * lg a := by
    rw [Real.logb,div_le_iff₀ (Real.log_pos ratio_gt)]
    have he : lg a * Real.log 2 = Real.log a := div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne'
    have hg := lg_nonneg ha
    linarith only [he,mul_le_mul_of_nonneg_left log_ratio hg,
      mul_le_mul_of_nonneg_left ln2_le hg]
  rw [← hl]
  linarith

theorem forget (A : Box) : lg (A.wx*A.wy) ≤ 1 + lg A.area := by
  have ha : A.wx*A.wy ≤ 2*A.area := by linarith [A.area_low]
  have h := lg_mono A.product_pos ha
  rw [lg,lg,Real.logb_mul (by norm_num) A.ap.ne',Real.logb_self_eq_one (by norm_num)] at h
  exact h

structure Separated (A B : Box) (q : ℝ) (k d n : ℕ) : Prop where
  count : d ≤ k
  depth : n ≤ 2*d
  keep : A.Retain B (25^d)
  cost : (n:ℝ) + lg (B.wx*B.wy) - lg A.area + q*ratio^d ≤ 12*q

variable {Ω Q : Type} {f : Ω → Q → Bool} {P : Ω → Prop} {x y : Ω → ℝ} {A : Box} {q : ℝ}

theorem separate_aux (cx : Cuts f P x) (cy : Cuts f P y)
    (hP : ∀ ω, P ω → A.Has (x ω) (y ω))
    (hq : 0 < q) (k : ℕ) (hk : 1/10 ≤ q*ratio^k) :
    Game f P (fun ω (out : Box × ℕ) n =>
      out.1.Has (x ω) (y ω) ∧ A.Separated out.1 q k out.2 n) := by
  induction k generalizing A q P with
  | zero =>
    apply Game.done (A,0)
    intro ω h
    rw [pow_zero] at hk
    refine ⟨hP ω h,le_rfl,le_rfl,⟨A.inside_refl,by simp,by simp⟩,?_⟩
    simp only [Nat.cast_zero,zero_add,pow_zero,mul_one]
    linarith [A.forget]
  | succ k ih =>
    by_cases h : 1/10 ≤ q
    · apply Game.done (A,0)
      intro ω hw
      refine ⟨hP ω hw,Nat.zero_le _,le_rfl,⟨A.inside_refl,by simp,by simp⟩,?_⟩
      simp only [Nat.cast_zero,zero_add,pow_zero,mul_one]
      linarith [A.forget]
    apply (block cx cy hP hq (not_le.mp h).le).bind
    intro B d
    by_cases hf : (d:ℝ) + lg B.area - lg A.area ≤ -q
    · let P' : Ω → Prop := fun ω => P ω ∧ B.Has (x ω) (y ω) ∧
        A.Retain B 25 ∧ d ≤ 2 ∧ ((d:ℝ) + lg B.area - lg A.area ≤ -q ∨
          (d:ℝ) + lg B.area - lg A.area ≤ 6*q ∧ B.Separate)
      have hr : 1/10 ≤ (q*ratio)*ratio^k := by rw [mul_assoc,← pow_succ'];exact hk
      have g := ih (P := P') (A := B) (cx.restrict (fun _ h => h.1))
        (cy.restrict (fun _ h => h.1)) (fun _ h => h.2.1) (mul_pos hq ratio_pos) hr
      apply g.ret (fun u _ => (u.1,u.2+1))
      intro ω hω o n ho
      obtain ⟨hmem,hgood⟩ := ho
      obtain ⟨he,hd,hkeep,hcost⟩ := hgood
      have hk' := hω.2.2.2.1
      refine ⟨hmem,Nat.succ_le_succ he,by omega,?_,?_⟩
      · rw [pow_succ']
        exact hω.2.2.1.trans hkeep (by norm_num)
      · rw [Nat.cast_add,pow_succ']
        have hstep : 12*(q*ratio) = 12*q + q := by unfold ratio;ring
        rw [hstep] at hcost
        linarith only [hcost,hf]
    · apply Game.done (B,1)
      intro ω hω
      obtain ⟨_,hmem,hkeep,hd,hor⟩ := hω
      obtain ⟨hcost,hsep⟩ := hor.resolve_left hf
      refine ⟨hmem,by omega,by omega,by simpa using hkeep,?_⟩
      rw [add_zero,← B.area_sep hsep,pow_one]
      unfold ratio
      linarith only [hcost,hq]

/-- Full separation with explicit constants, in the coordinates where the
order-constrained rectangle has uniform density. -/
theorem separate (cx : Cuts f P x) (cy : Cuts f P y)
    (hP : ∀ ω, P ω → A.Has (x ω) (y ω)) (hq : 0 < q) :
    Game f P (fun ω (out : Box × ℕ) n =>
      out.1.Has (x ω) (y ω) ∧ A.Separated out.1 q (fuel q) out.2 n) := by
  by_cases hs : A.Separate
  · apply Game.done (A,0)
    intro ω hw
    refine ⟨hP ω hw,Nat.zero_le _,le_rfl,⟨A.inside_refl,by simp,by simp⟩,?_⟩
    rw [Nat.cast_zero,zero_add,← A.area_sep hs,sub_self,zero_add,pow_zero,mul_one]
    linarith
  · exact separate_aux cx cy hP hq _ (fuel_enough hq)

end
end Sorting.Box
