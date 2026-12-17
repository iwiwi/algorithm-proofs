module

public import Sorting.Groups

@[expose] public section

/-!
# Progress by producing pivots and ordinary intervals
-/

namespace Sorting.Stock
noncomputable section
open Finset Tourney

variable {I Ω Q : Type} [Fintype I] {c : Spec} {τ : I → Tag} {y : I → Span}
  {F : Ω → Q → Bool} {P : Ω → Prop} {X : I → Ω → ℝ}

structure Starter (c : Spec) (τ : I → Tag) (y : I → Span)
    (F : Ω → Q → Bool) (P : Ω → Prop) (X : I → Ω → ℝ) : Prop where
  rules : InitialRules c
  state : Stable c τ y
  oracle : Oracle F P X
  here : ∀ ω, P ω → Located X ω y

structure Engine (c : Spec) (τ : I → Tag) (y : I → Span)
    (F : Ω → Q → Bool) (P : Ω → Prop) (X : I → Ω → ℝ) : Prop where
  rules : LocalRules c
  state : Stable c τ y
  oracle : Oracle F P X
  here : ∀ ω, P ω → Located X ω y

theorem Engine.starter (h : Engine c τ y F P X) : Starter c τ y F P X :=
  ⟨h.rules.initial,h.state,h.oracle,h.here⟩

def destination (c : Spec) (a : Bool) (x : Key) :=
  if c.h.direct then Tag.goal a x else Tag.whole a x
def price (c : Spec) := if c.h.direct then fourth else second
theorem price_bound (c : Spec) : second ≤ price c := by
  unfold price
  split
  · exact c23.trans c34
  · exact le_rfl

theorem charge (c : Spec) {r : Tag} {k : ℝ} (fresh : Bool)
    (hr : cost r = k*credit fresh/2) {u : Finset I} (hs : u ⊆ bin τ r) :
    ∑ i ∈ u, c.β (τ i) ≤ (c.h.b*k*credit fresh/2)*u.card := by
  rw [value_bin c hs,Spec.β,hr]
  exact le_of_eq (by ring)

namespace Starter
variable [DecidableEq I] (h : Starter c τ y F P X) {u : Finset Key} {v : Finset ℕ}
  {a : Bool}
include h

theorem fresh {α : Type} {s : Finset α} {f : α → ℝ} {δ : ℝ}
    (hn : size c.top ≤ (bin τ .raw).card) (hg : Garden s f δ true)
    (hb : Budget c.top c.B c.θ (c.h.b*first) δ c.η true)
    (hh : ∀ z, Hit s f δ 1 z → ∃ t, c.correct t z ∧ ¬loaded c τ t ∧
      rank t < rank .raw ∧ cost t = first) :
    Progress c τ y F P X := by
  obtain ⟨w,hw,hm⟩ := exists_subset_card_eq hn
  have hy (i) (hi : i ∈ w) : (y i).lo = 0 ∧ (y i).hi = 1 :=
    h.state.in_bin (hw hi)
  have hx (ω) (hω : P ω) (i) (hi : i ∈ w) : 0 ≤ X i ω ∧ X i ω ≤ 1 := by
    simpa only [Span.Has,(hy _ hi).1,(hy _ hi).2] using h.here ω hω i
  have he (i) (hi : i ∈ w) :
      1/10 ≤ (y i).len ∧ (y i).len ≤ 1 ∧ 1-(y i).len ≤ c.η := by
    rw [Span.len,(hy _ hi).1,(hy _ hi).2,sub_zero,sub_self]
    exact ⟨by norm_num,le_rfl,by unfold Spec.η;positivity⟩
  apply (harvest hg hb h.oracle hm (by norm_num : (1:ℝ)/10 ≤ 1) le_rfl he hx).ret
    (fun z _ => patch w z y)
  rintro ω hω z d ⟨hz,t,ht,h₁,h₂⟩
  have hw' := card_pos.mp (hm.symm ▸ size_pos c.top : 0 < w.card)
  refine install (a := c.h.b*first) h.state (h.here ω hω) hw' ht
    ((card_le_card ht).trans (hm.le.trans h.rules.tc)) ?_ hz ?_
    (h₂.trans (sub_le_sub_left (charge c (k := first) true rfl hw) _))
  · intro i hi
    rw [mem_bin.mp (hw hi)];exact (by decide : 0 < rank .raw)
  · intro i hi
    obtain ⟨r,hs,hc,hr,he⟩ := hh _ (h₁ i hi)
    exact ⟨r,hs,hc,by rw [mem_bin.mp (hw (ht hi))];exact hr,by rw [Spec.β,he]⟩

theorem enter (hn : size c.top ≤ (bin τ .raw).card) (hu : c.h.Active u)
    (hw : ∀ x ∈ u, ¬loaded c τ (.entry a x)) :
    Progress c τ y F P X := by
  obtain ⟨s,hs,hg⟩ := c.h.front hu a
  apply h.fresh hn hg h.rules.entry
  intro z hz
  obtain ⟨j,hj,he⟩ := Layout.entry_of_hit hz
  exact ⟨.entry a j,⟨hu.1 (hs hj),he⟩,hw j (hs hj),by simp [rank],rfl⟩

theorem finish_whole (hu : c.h.Active u)
    (hw : ∀ x ∈ u, loaded c τ (.entry a x) ∧ ¬loaded c τ (destination c a x)) :
    Progress c τ y F P X := by
  obtain ⟨x,hx,s,_,ht⟩ := c.h.back hu a
  have hy (i) (hi : i ∈ bin τ (.entry a x)) : c.h.Entry a x (y i) :=
    (show x ∈ c.h.keys ∧ c.h.Entry a x (y i) from h.state.in_bin hi).2
  have hh (i) (hi : i ∈ bin τ (.entry a x)) := (hy i hi).bounds (hu.1 hx)
  obtain ⟨w,hs,hm,hc⟩ := grouping h.rules (hw x hx).1 h.rules.gt (fun i => (y i).hi)
    (fun i hi => ⟨by linarith only [(hh i hi).1],by linarith only [(hh i hi).2]⟩)
  have hw' := card_pos.mp (hm.symm ▸ size_pos c.top : 0 < w.card)
  obtain ⟨j,hj,hmx⟩ := w.exists_max_image (fun i => (y i).hi) hw'
  obtain ⟨hg,ha⟩ := ht (y j).hi (by linarith only [(hy _ (hs hj)).2,c.h.wpos])
  have h₁ : 1/10 ≤ (y j).hi := by linarith only [(hh _ (hs hj)).1]
  have h₂ : (y j).hi ≤ 1 := by linarith only [(hh _ (hs hj)).2]
  have he (i) (hi : i ∈ w) :
      1/10 ≤ (y i).len ∧ (y i).len ≤ (y j).hi ∧ (y j).hi-(y i).len ≤ c.η := by
    rw [Span.len,(hy i (hs hi)).1,sub_zero]
    exact ⟨by linarith only [(hh _ (hs hi)).1],hmx i hi,(le_abs_self _).trans (hc j hj i hi)⟩
  have hb (ω) (hω : P ω) (i) (hi : i ∈ w) : 0 ≤ X i ω ∧ X i ω ≤ (y j).hi := by
    have hxi := h.here ω hω i
    exact ⟨(hy i (hs hi)).1 ▸ hxi.1,hxi.2.trans (hmx i hi)⟩
  apply (reverse_harvest hg h.rules.whole h.oracle hm h₁ h₂ he hb).ret
    (fun z _ => patch w z y)
  rintro ω hω z d ⟨hz,t,ht',h₃,h₄⟩
  refine install (a := c.h.b*price c) h.state (h.here ω hω) hw' ht'
    ((card_le_card ht').trans (hm.le.trans h.rules.tc)) ?_ hz ?_
    (h₄.trans (sub_le_sub
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (price_bound c) c.h.bp.le)
        (Nat.cast_nonneg _)) (charge c (k := second) false rfl hs)))
  · intro i hi
    rw [mem_bin.mp (hs hi)];simp [rank]
  · intro i hi
    obtain ⟨k,hk,hk'⟩ := ha _ (h₃ i hi).1 (h₃ i hi).2
    refine ⟨destination c a k,?_,(hw k hk).2,?_,?_⟩
    · by_cases hd : c.h.direct = true
      · simp only [destination,hd,ite_true,Spec.correct,Layout.Done]
        exact ⟨hu.1 hk,hk',h.rules.precise hd⟩
      · simp only [destination,hd,Spec.correct]
        exact ⟨hu.1 hk,hk'⟩
    · rw [mem_bin.mp (hs (ht' hi))]
      unfold destination
      split <;> simp [rank]
    · unfold Spec.β destination price
      split <;> rfl

end Starter

namespace Engine
variable [DecidableEq I] (h : Engine c τ y F P X) {v : Finset ℕ}
include h

theorem pivots (hn : size c.top ≤ (bin τ .raw).card) (hv : v ⊆ Lines.usable c.H)
    (hm : c.H ≤ 100*v.card) (hw : ∀ j ∈ v, ¬loaded c τ (.pivot j)) :
    Progress c τ y F P X := by
  apply h.starter.fresh hn (Lines.desired_garden h.rules.scales hv hm) h.rules.pivot
  intro z hz
  obtain ⟨j,hj,he⟩ := Lines.pivot_hit h.rules.scales hv hz
  exact ⟨.pivot j,⟨hv hj,he⟩,hw j hj,by simp [rank],rfl⟩

end Engine
end
end Sorting.Stock
