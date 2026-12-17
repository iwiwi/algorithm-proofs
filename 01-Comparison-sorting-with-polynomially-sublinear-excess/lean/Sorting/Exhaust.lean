module

public import Sorting.Liability

@[expose] public section

/-!
# Iteration and the worst-path savings on the unit interval
-/

namespace Sorting.Stock
noncomputable section
open Finset Tourney

def gain := base/500
theorem gain_p : 0 < gain := div_pos base_p (by norm_num)

structure Abundant (c : Spec) (N : ℕ) : Prop where
  rules : InitialRules c
  staged : c.h.direct = false → LocalRules c
  speeds : c.H ≤ c.h.keys.card
  top : 2*size c.top ≤ N
  floor : (N:ℝ)*base ≤ 2*c.h.keys.card*c.cap
  ceil : (c.h.keys.card:ℝ)*c.cap ≤ N*base

variable {I Ω Q : Type} [Fintype I] [DecidableEq I] {c : Spec} {τ : I → Tag}
  {y z : I → Span} {F : Ω → Q → Bool} {P : Ω → Prop} {X : I → Ω → ℝ}
  {d : ℕ} {A : ℝ}

theorem terminal (h : Stable c τ y) (hN : Abundant c (Fintype.card I))
    (ht : (bin τ .raw).card < size c.top ∨ Full c τ) :
    ∃ m, Match.Pairs y c.h.target c.h.b univ m ∧
      (∑ i, cost (τ i)) ≤ Fintype.card I*(base-gain) + (m:ℝ)/4 := by
  have hh := h.liabilities hN.speeds
  rcases ht with ht|ht
  · refine ⟨0,.nil _,?_⟩
    have h₁ : 2*((bin τ .raw).card:ℝ) ≤ Fintype.card I := by
      exact_mod_cast (Nat.mul_le_mul_left 2 ht.le).trans hN.top
    rw [gain,Nat.cast_zero]
    linarith only [hh,hN.ceil,mul_le_mul_of_nonneg_right h₁ base_p.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) base_p.le]
  · obtain ⟨m,hm,he⟩ := ht.matching h
    have h₁ : ((bin τ .raw).card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ _
    have h₂ : (c.h.keys.card:ℝ)*c.cap ≤ 5*m := by exact_mod_cast he
    refine ⟨m,hm,?_⟩
    rw [gain]
    linarith only [hh,hN.floor,h₂,mul_le_mul_of_nonneg_right h₁ base_p.le,
      Nat.cast_nonneg (α := ℝ) m]

def Produced (c : Spec) (X : I → Ω → ℝ) (A : ℝ) (ω : Ω)
    (z : I → Span) (d : ℕ) : Prop :=
  (∀ i, (z i).Within 1 ∧ (z i).Has (X i ω)) ∧
  ∃ m : ℕ, Match.Pairs z c.h.target c.h.b univ m ∧
    (d:ℝ) + (∑ i, (z i).fee c.B c.θ) - m*(c.h.b/4) ≤ A

def allowance (c : Spec) (τ : I → Tag) (y : I → Span) :=
  potential c τ y + c.h.b*(Fintype.card I*(base-gain))

theorem Starter.stop (h : Starter c τ y F P X) (hN : Abundant c (Fintype.card I))
    (ht : (bin τ .raw).card < size c.top ∨ Full c τ) :
    Game F P (Produced c X (allowance c τ y)) := by
  obtain ⟨m,hm,he⟩ := terminal h.state hN ht
  apply Game.done y
  intro ω hω
  refine ⟨fun i => ⟨h.state.unit i,h.here ω hω i⟩,m,hm,?_⟩
  simp only [allowance,potential,Spec.β,sum_sub_distrib,← mul_sum,Nat.cast_zero]
  linarith only [mul_le_mul_of_nonneg_left he c.h.bp.le]

theorem Starter.proceed (h : Starter c τ y F P X) (hN : Abundant c (Fintype.card I))
    (hn : size c.top ≤ (bin τ .raw).card) : Progress c τ y F P X ∨ Full c τ := by
  cases hd : c.h.direct
  · exact Engine.replenish ⟨hN.staged hd,h.state,h.oracle,h.here⟩ hn
  · exact h.direct hd hn

theorem Starter.run (h : Starter c τ y F P X) (hN : Abundant c (Fintype.card I)) :
    Game F P (Produced c X (allowance c τ y)) := by
  generalize he : weight τ = n
  induction n using Nat.strong_induction_on generalizing τ y P with
  | ind n ih =>
    rcases lt_or_ge (bin τ .raw).card (size c.top) with hn|hn
    · exact h.stop hN (.inl hn)
    rcases h.proceed hN hn with hg|hf
    · apply Game.bind hg
      intro z d
      by_cases hh : ∃ ω, P ω ∧ Step c τ y X ω z d
      · obtain ⟨_,_,_,σ,hs,hw,hc⟩ := hh
        have ha : Starter c σ z F (fun ω => P ω ∧ Step c τ y X ω z d) X :=
          ⟨h.rules,hs,h.oracle.restrict (fun _ h => h.1),fun _ h => h.2.1⟩
        have hr := ih (weight σ) (hw.trans_eq he) ha rfl
        apply hr.mono (fun _ h => h)
        rintro ω _ o e ⟨ho,m,hm,hcost⟩
        refine ⟨ho,m,hm,?_⟩
        rw [Nat.cast_add]
        unfold allowance at hcost ⊢
        linarith only [hc,hcost]
      · exact Game.done y fun ω hω => (hh ⟨ω,hω⟩).elim
    · exact h.stop hN (.inr hf)

def unit : Span := ⟨0,1,zero_lt_one⟩

theorem start (hN : Abundant c (Fintype.card I))
    (ho : Oracle F P X) (hx : ∀ ω, P ω → ∀ i, 0 ≤ X i ω ∧ X i ω ≤ 1) :
    Game F P (Produced c X (Fintype.card I*(c.B-gain*c.h.b))) := by
  have hs : Stable c (fun _ : I => .raw) (fun _ => unit) := by
    refine ⟨fun _ => ⟨le_rfl,le_rfl⟩,fun _ => ⟨rfl,rfl⟩,?_⟩
    intro r hr _
    simp [bin,Ne.symm hr]
  have hh : Starter c (fun _ => .raw) (fun _ => unit) F P X := ⟨hN.rules,hs,ho,hx⟩
  have he : unit.fee c.B c.θ = c.B := by simp [Span.fee,Span.price,Span.len,unit,lg,Real.logb]
  have hc : allowance c (fun _ : I => .raw) (fun _ => unit) =
      Fintype.card I*(c.B-gain*c.h.b) := by
    simp only [allowance,potential,he,Spec.β,cost,sum_const,card_univ,nsmul_eq_mul]
    ring
  rw [← hc]
  exact hh.run hN

end
end Sorting.Stock
