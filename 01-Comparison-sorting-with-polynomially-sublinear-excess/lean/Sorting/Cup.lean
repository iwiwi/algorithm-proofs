module

public import Sorting.Band

@[expose] public section

/-!
# A balanced knockout tournament with actual label comparisons
-/

namespace Sorting
open Finset

variable {Ω I Q : Type} {f : Ω → Q → Bool} {P P' : Ω → Prop} {g : I → Ω → ℝ}

structure Oracle (f : Ω → Q → Bool) (P : Ω → Prop) (g : I → Ω → ℝ) : Prop where
  cut : ∀ i, Cuts f P (g i)
  cmp : ∀ i j, i ≠ j → ∃ q : Q, ∀ ω, P ω →
    (f ω q = true → g i ω ≤ g j ω) ∧ (f ω q = false → g j ω ≤ g i ω)

theorem Oracle.restrict (c : Oracle f P g) (h : ∀ ω, P' ω → P ω) : Oracle f P' g := by
  refine ⟨fun i => (c.cut i).restrict h,?_⟩
  intro i j he
  obtain ⟨q,hq⟩ := c.cmp i j he
  exact ⟨q,fun ω hω => hq ω (h ω hω)⟩

theorem Oracle.real (P : (I → ℝ) → Prop) : Oracle realAnswer P (fun i ω => ω i) := by
  refine ⟨fun i => Cuts.real i _,fun i j h => ⟨.cmp i j h,fun ω _ => ?_⟩⟩
  simp [realAnswer]
  exact le_of_lt

namespace Tourney

variable [DecidableEq I] {u v : Finset I} {j : ℕ} {x y : I}

/-- Internal positions in the comparison tournament are represented by
proofs about the subpromise, never by observations of unknown real values. -/
inductive Cup (g : I → Ω → ℝ) (P : Ω → Prop) : ℕ → Finset I → I → Prop where
  | atom (i : I) : Cup g P 0 {i} i
  | merge {j : ℕ} {u v : Finset I} {x y : I} : Disjoint u v → Cup g P j u x →
      Cup g P j v y → (∀ ω, P ω → g y ω ≤ g x ω) → Cup g P (j+1) (u ∪ v) x

theorem Cup.weaken (h : Cup g P j u x) (hp : ∀ ω, P' ω → P ω) : Cup g P' j u x := by
  induction h with
  | atom => exact .atom _
  | merge hd _ _ he ih ik => exact .merge hd ih ik (fun ω hω => he ω (hp ω hω))

theorem Cup.member (h : Cup g P j u x) : x ∈ u := by
  induction h with
  | atom => exact mem_singleton_self _
  | merge _ _ _ _ ih _ => exact mem_union_left _ ih

theorem Cup.card (h : Cup g P j u x) : u.card = size j := by
  induction h with
  | atom => simp [size]
  | merge hd _ _ _ ih ik => rw [card_union_of_disjoint hd,ih,ik,size_succ];omega

theorem Cup.maximal (h : Cup g P j u x) {ω : Ω} (hω : P ω) :
    ∀ i ∈ u, g i ω ≤ g x ω := by
  induction h with
  | atom => simp
  | merge hd _ _ he ih ik =>
    intro i hi
    exact (mem_union.mp hi).elim (ih i) (fun h => (ik i h).trans (he ω hω))

theorem halve (hc : u.card = size (j+1)) :
    ∃ v w : Finset I, v ∪ w = u ∧ Disjoint v w ∧ v.card = size j ∧ w.card = size j := by
  rw [size_succ] at hc
  obtain ⟨v,hv,hcard⟩ := exists_subset_card_eq (show size j ≤ u.card by omega)
  have hsum := card_union_of_disjoint (show Disjoint v (u \ v) from disjoint_sdiff)
  have he := union_sdiff_of_subset hv
  rw [he] at hsum
  exact ⟨v,u \ v,he,disjoint_sdiff,hcard,by omega⟩

/-- The output records the winner and an explicit set of possible inputs
on which the claimed tournament inequalities hold. -/
theorem knockout (c : Oracle f P g) (hc : u.card = size j) :
    Game f P (fun ω (o : I × (Ω → Prop)) d =>
      o.2 ω ∧ Cup g o.2 j u o.1 ∧ d + 1 = size j) := by
  induction j generalizing u P with
  | zero =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp hc
    exact Game.done (i,P) (fun _ h => ⟨h,.atom _,rfl⟩)
  | succ j ih =>
    obtain ⟨v,w,rfl,hd,hv,hw⟩ := halve hc
    apply (ih c hv).bind
    rintro ⟨x,R⟩ d
    let P₁ (ω) := P ω ∧ R ω ∧ Cup g R j v x ∧ d+1 = size j
    apply (ih (c.restrict (P' := P₁) fun _ h => h.1) hw).bind
    rintro ⟨y,S⟩ e
    let P₂ (ω) := P₁ ω ∧ S ω ∧ Cup g S j w y ∧ e+1 = size j
    by_cases hxy : x = y
    · apply Game.done (x,P₂)
      intro ω h
      have hx := h.1.2.2.1.member
      have hy := h.2.2.1.member
      exact False.elim (disjoint_left.mp hd hx (hxy.symm ▸ hy))
    obtain ⟨q,hq⟩ := c.cmp x y hxy
    apply Game.ask q
    · let R' (ω) := P₂ ω ∧ f ω q = true
      apply Game.done (y,R')
      intro ω h
      have hc₁ := h.1.1.2.2.1.weaken (P' := R') (fun _ h => h.1.1.2.1)
      have hc₂ := h.1.2.2.1.weaken (P' := R') (fun _ h => h.1.2.1)
      have h₁ := h.1.1.2.2.2
      have h₂ := h.1.2.2.2
      refine ⟨h,?_,by rw [size_succ];omega⟩
      rw [union_comm]
      exact Cup.merge hd.symm hc₂ hc₁ (fun ω h => (hq ω h.1.1.1).1 h.2)
    · let R' (ω) := P₂ ω ∧ f ω q = false
      apply Game.done (x,R')
      intro ω h
      have hc₁ := h.1.1.2.2.1.weaken (P' := R') (fun _ h => h.1.1.2.1)
      have hc₂ := h.1.2.2.1.weaken (P' := R') (fun _ h => h.1.2.1)
      have h₁ := h.1.1.2.2.2
      have h₂ := h.1.2.2.2
      exact ⟨h,Cup.merge hd hc₁ hc₂ (fun ω h => (hq ω h.1.1.1).2 h.2),by rw [size_succ];omega⟩

end Tourney
end Sorting
