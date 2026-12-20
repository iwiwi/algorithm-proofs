module

public import Lift.Coverage

/-! # Comparing real scales with logarithms of rational brackets -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Scales

/-- Both rational sequences converge to x. Their logarithms bound
u from opposite sides. This relation suffices for fractional powers. -/
def LogOf (x u : QReal) : Prop :=
  ∃ a b : CSeq, mk a=x ∧ mk b=x ∧ ∀ i, 0<a.seq i ∧ 0<b.seq i ∧
    ln (a.seq i) ≤ u ∧ u ≤ ln (b.seq i)

variable {x y u v : QReal} {p q : Rat}

theorem rational_log (hp : 0<p) : LogOf (ofRat p) (ln p) :=
  ⟨CSeq.const p,CSeq.const p,rfl,rfl,fun _ => ⟨hp,hp,le_refl _,le_refl _⟩⟩

theorem LogOf.mono (h : LogOf x u) (k : LogOf y v) (e : u≤v) : x≤y := by
  obtain ⟨a,b,rfl,_,ha⟩ := h
  obtain ⟨c,d,_,rfl,hd⟩ := k
  change CSeq.Le a d
  intro ε hε
  refine ⟨0,fun i _ => ?_⟩
  have hi := le_of_ln_le (ha i).1 (hd i).2.1
    (le_trans (ha i).2.2.1 (le_trans e (hd i).2.2.2))
  grind

theorem LogOf.lt (h : LogOf x u) (k : LogOf y v) (e : x<y) : u<v :=
  fun t => e (k.mono h t)

theorem LogOf.mul (h : LogOf x u) (k : LogOf y v) : LogOf (x*y) (u+v) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  obtain ⟨c,d,hc,hd,k⟩ := k
  refine ⟨product a c,product b d,by rw [← mul_def,ha,hc],by rw [← mul_def,hb,hd],?_⟩
  intro i
  obtain ⟨ha,hb,ha',hb'⟩ := h i
  obtain ⟨hc,hd,hc',hd'⟩ := k i
  simp only [product,ln_mul ha hc,ln_mul hb hd]
  exact ⟨rat_mul_pos ha hc,rat_mul_pos hb hd,by grind,by grind⟩

theorem between (h : x<y) : ∃ q, x<ofRat q ∧ ofRat q<y := by
  revert h
  refine ind₂ x y fun a b h => ?_
  obtain ⟨e,he,N,hN⟩ := gap h
  obtain ⟨M,hM⟩ := a.cauchy (e/4) (by grind)
  let i := max M N
  refine ⟨a.seq i + e/2,?_,?_⟩
  · intro k
    obtain ⟨K,hK⟩ := k (e/8) (by grind)
    let j := max M K
    have h₀ : a.seq i + e/2 ≤ a.seq j + e/8 := hK j (by unfold j;omega)
    have h₁ := (rat_abs_lt_iff _ _).mp (hM i j (by unfold i;omega) (by unfold j;omega))
    grind
  · intro k
    obtain ⟨K,hK⟩ := k (e/8) (by grind)
    let j := max i K
    have h₀ : b.seq j ≤ a.seq i + e/2 + e/8 := hK j (by unfold j;omega)
    have h₁ := (rat_abs_lt_iff _ _).mp (hM i j (by unfold i;omega) (by unfold j i;omega))
    have := hN j (by unfold j i;omega)
    grind

theorem positive_rat (h : 0<ofRat q) : 0<q := by
  apply Classical.byContradiction
  intro k
  have h₀ := ofRat_le_ofRat.mpr (show q≤0 by grind)
  rw [embed_zero] at h₀
  exact h h₀

private theorem adjacent (f : Nat → Rat) (n : Nat)
    (lo : ln (f 0) ≤ u) (hi : u ≤ ln (f (n+1))) :
    ∃ i, ln (f i)≤u ∧ u≤ln (f (i+1)) := by
  induction n with
  | zero => exact ⟨0,lo,hi⟩
  | succ n ih =>
    rcases total (ln (f (n+1))) u with h|h
    · exact ⟨n+1,h,hi⟩
    exact ih h

private theorem bracket (hp : 0<p) (hq : 0<q)
    (hl : ln p ≤ u) (hr : u ≤ ln q) {e : Rat} (he : 0<e) :
    ∃ a, 0<a ∧ ln a≤u ∧ u≤ln (a+e) := by
  obtain ⟨N,hN⟩ := rat_exists_nat_gt (q/e)
  let f := fun n : Nat => p+(n:Rat)*e
  have pos (n : Nat) : 0<f n := by
    have := rat_mul_nonneg (rat_natCast_nonneg n) (Rat.le_of_lt he)
    unfold f;grind
  have hN' : q≤f (N+1) := by
    have h := Rat.mul_lt_mul_of_pos_right hN he
    rw [rat_div_mul_cancel (Rat.ne_of_gt he)] at h
    unfold f
    rw [Rat.natCast_add]
    grind
  have h₀ : ln (f 0) ≤ u := by rw [show f 0=p by unfold f;grind];exact hl
  obtain ⟨i,hi,hj⟩ := adjacent f N h₀ (le_trans hr (ln_mono hq hN'))
  rw [show f (i+1)= f i+e by unfold f;rw [Rat.natCast_add];grind] at hj
  exact ⟨f i,pos i,hi,hj⟩



private def precision (n : Nat) : Rat := 1/((n+1:Nat):Rat)

private theorem precision_pos (n : Nat) : 0<precision n :=
  rat_div_pos (by decide) (rat_natCast_pos (Nat.succ_pos n))

private theorem precise {e : Rat} (he : 0<e) : ∃ N, ∀ i≥N, precision i < e := by
  obtain ⟨N,hN,h⟩ := rat_exists_div_lt (show (0:Rat)≤1 by decide) he
  refine ⟨N,fun i hi => ?_⟩
  have h₀ : (N:Rat)≤((i+1:Nat):Rat) := by exact_mod_cast (show N≤i+1 by omega)
  have := rat_div_le_div_of_nonneg_left (show (0:Rat)≤1 by decide) (rat_natCast_pos hN) h₀
  unfold precision;grind

theorem realize (hp : 0<p) (hq : 0<q) (hl : ln p ≤ u) (hr : u ≤ ln q) :
    ∃ x, LogOf x u := by
  let a := fun n => Classical.choose (bracket hp hq hl hr (precision_pos n))
  let b := fun n => a n + precision n
  have prop (i : Nat) : 0<a i ∧ ln (a i)≤u ∧ u≤ln (b i) :=
    Classical.choose_spec (bracket hp hq hl hr (precision_pos i))
  have pos (n : Nat) : 0<b n := by
    have := (prop n).1
    have := precision_pos n
    unfold b;grind
  have near (i j : Nat) : a i≤b j :=
    le_of_ln_le (prop i).1 (pos j) (le_trans (prop i).2.1 (prop j).2.2)
  let A : CSeq := ⟨a,by
    intro e he
    obtain ⟨N,hN⟩ := precise he
    refine ⟨N,fun i j hi hj => ?_⟩
    have := hN i hi
    have := hN j hj
    have := near i j
    have := near j i
    rw [rat_abs_lt_iff];unfold b at *;grind⟩
  let B : CSeq := ⟨b,by
    intro e he
    obtain ⟨N,hN⟩ := precise he
    refine ⟨N,fun i j hi hj => ?_⟩
    have := hN i hi
    have := hN j hj
    have := near i j
    have := near j i
    rw [rat_abs_lt_iff];unfold b at *;grind⟩
  refine ⟨mk A,A,B,rfl,?_,fun i => ⟨(prop i).1,pos i,(prop i).2⟩⟩
  apply Quot.sound
  intro e he
  obtain ⟨N,hN⟩ := precise he
  refine ⟨N,fun i hi => ?_⟩
  have := hN i hi
  have := precision_pos i
  change (a i + precision i - a i).abs < e
  rw [rat_abs_lt_iff];grind

end Scales

end VariableTree.Analysis
