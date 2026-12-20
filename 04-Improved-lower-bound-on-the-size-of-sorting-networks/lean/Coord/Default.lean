module

public import Coord.Move

/-! # Paying for an existing promise using its reserve -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

open Plays

variable {S : Nat} {c : Scope S} {o : Bool} {q : Request S} {j : Job S} {m : Stock S}
variable {I J : Offer S} {i v : Fin S} {l : List (Fin S)} {k : Stamp}

def Job.Fair (c : Scope S) : Job S → Prop
  | .one _ i | .C i => Coordinated.Fair c i
  | _ => True

def Job.normal : Job S → Bool
  | .marked _ => false
  | _ => true

def Job.role : Job S → Role
  | .A => .A
  | .W => .W
  | .K => .simple .K
  | .C _ => .simple .C
  | .one k _ => .simple k.tag
  | .marked h => .simple (if h then .K else .C)

def Job.call (m : Stock S) (o : Bool) : Job S → Request S
  | .one k i => ask k (m.plain o i)
  | .C i => some (m.plain o i)
  | _ => none

theorem Job.Fair.next (hf : j.Fair c) : j.Fair c.next := by
  cases j <;> first | exact hf | exact Coordinated.Fair.next hf

theorem Job.Fair.call (hf : j.Fair c) (hm : m.Ready c) (o : Bool) :
    j.need c o (j.call m o) := by
  cases j with
  | one k _ => exact request_one k (hm.plain hf o)
  | C _ => exact hm.plain hf o
  | _ => trivial

def Prepaid (m : Stock S) (I : Offer S) (l : List (Fin S)) :=
  ∀ τ : Tax S, (∀ i, 0 ≤ τ i) → sumListRat τ l ≤ I.reserve τ + 20*m.cost τ

theorem Prepaid.empty (hp : Prepaid m I l) {τ : Tax S} (hn : ∀ i, 0 ≤ τ i) :
    0 ≤ I.reserve τ + 20*m.cost τ := Rat.le_trans (list_sum_nn hn l) (hp τ hn)

theorem Job.gives.unit_data {G : Guard S}
    (hg : Cone c o i G) (h : Job.gives c o (.one k i) (ask k G) I)
    (hc : ∀ τ : Tax S, (∀ a, 0 ≤ τ a) → fee G τ ≤ τ i + m.cost τ) :
    ∃ A, I = unitOffer k i A c o ∧ A.Fits c o k.tag.bias ∧
      (∀ x, A.bit c o x ≤ G.bit c o x) ∧
      (∀ τ : Tax S, (∀ a, 0 ≤ τ a) →
        sumListRat τ A.t.touch + fee G τ ≤ I.reserve τ + 20*m.cost τ) := by
  obtain ⟨A,rfl,hj,h1,h2,h3⟩ := h.one_view hg
  refine ⟨A,rfl,hj,h3,?_⟩
  intro τ hn
  have := m.cost_nn hn; have := hn i
  have ha := hc τ hn
  change fee A τ + fee G τ ≤ unitBank k i A τ + _
  unfold unitBank
  split
  · grind
  · next h => rw [h2 h]; grind

theorem Job.gives.default_one (hm : m.Ready c) (hf : Coordinated.Fair c i)
    (h : Job.gives c o (.one k i) (ask k (m.plain o i)) I) :
    ∃ A, I = unitOffer k i A c o ∧ A.Fits c o k.tag.bias ∧
      (∀ x, A.bit c o x ≤ (m.plain o i).bit c o x) ∧
      (∀ τ : Tax S, (∀ a, 0 ≤ τ a) →
        sumListRat τ A.t.touch + fee (m.plain o i) τ ≤ I.reserve τ + 20*m.cost τ) :=
  h.unit_data (hm.plain hf o) (fun _ hn => m.plain_fee _ _ hn)

theorem pre_C (c : Scope S) (o : Bool) (i : Fin S) (m : Stock S) :
    Prepaid m (coneOffer i (m.plain o i) c o) (m.plain o i).t.touch := by
  intro τ hn
  have := hn i; have := m.cost_nn hn; have := m.plain_fee i o hn
  change fee (m.plain o i) τ ≤ coneBank i (m.plain o i) τ + _
  unfold coneBank; grind

theorem Job.gives.ordinary (hm : m.Ready c) (hf : j.Fair c) (hn : j.normal = true)
    (h : j.gives c o (j.call m o) I) :
    I.r = j.role ∧ ∃ l, Available c o I l ∧ Prepaid m I l := by
  cases j with
  | marked => contradiction
  | A =>
    cases h with
    | A hy =>
      refine ⟨rfl,[],available_A hy,?_⟩
      intro τ hn; have := m.cost_nn hn; simp only [unlimited,sumListRat]; grind
  | W =>
    cases h with
    | W hy hj he =>
      refine ⟨rfl,_,available_W hy hj he,?_⟩
      intro τ hn; have := m.cost_nn hn; simp only [promoted]; grind
  | K =>
    cases h with
    | K hj =>
      refine ⟨rfl,_,available_simple (j:=.K) hj _,?_⟩
      intro τ hn; have := m.cost_nn hn; simp only [topOffer,simple,fee]; grind
  | C i =>
    cases h with
    | C hj => exact ⟨rfl,_,available_simple (j:=.C) hj.1 _,pre_C _ _ _ _⟩
  | one k i =>
    obtain ⟨A,rfl,hA,_,hh⟩ := Job.gives.default_one (k:=k) hm hf h
    refine ⟨rfl,_,available_simple hA _,?_⟩
    intro τ hn
    have := hh τ hn; have := fee_nn (m.plain o i) hn
    grind

theorem Job.gives.reserve (hm : m.Ready c) (hf : j.Fair c)
    (h : j.gives c o (j.call m o) I) {τ : Tax S} (hn : ∀ i, 0 ≤ τ i) :
    0 ≤ I.reserve τ + 20*m.cost τ := by
  by_cases h1 : j.normal = true
  · obtain ⟨_,_,_,hp⟩ := h.ordinary hm hf h1; exact hp.empty hn
  cases j <;> try contradiction
  cases h
  have := m.cost_nn hn
  simp only [Coordinated.marked,simple]; split <;> grind

def Pay (m : Stock S) (v : Fin S) (I : Offer S) (l : List (Fin S)) :=
  ∀ τ : Tax S, (∀ i, 0 ≤ τ i) → ε + sumListRat τ l ≤ I.reserve τ + mint m v false τ

theorem Prepaid.pay (h : Prepaid m I l) (v : Fin S) :
    Pay m v I (m.fresh::l) := by
  intro τ hn
  have := cost_kit hn m; have := hn v; have := h τ hn
  simp only [sumListRat,mint,ib_zero]; grind

theorem Prepaid.both {r : List (Fin S)} (h : Prepaid m I l) (h' : Prepaid m J r)
    (v : Fin S) (o : Bool) (Y Z : Obs S) :
    Funds (.due false I) (.due o J) (.done Y) (.done Z) .null .null
      (m.fresh::(l++r)) ε (mint m v false) := by
  intro τ hn
  have := cost_kit hn m; have := hn v; have := h τ hn; have := h' τ hn
  simp only [Cell.reserve,sumListRat,sumListRat_append,mint,ib_zero]; grind

theorem Job.pool (hm : m.Ready c) (hf : j.Fair c) (hn : j.normal = true) (o : Bool) (v : Fin S) :
    ∃ q, j.need c o q ∧ ∀ {I Y}, j.gives c o q I → Good c o Y →
      ∃ l, PoolRule c o I Y l ∧ Pay m v I l := by
  cases j with
  | marked => contradiction
  | A =>
    refine ⟨none,trivial,?_⟩
    intro I Y hh hy; cases hh with
    | A hz =>
      refine ⟨_,A_pool hm.fresh hy hz,?_⟩
      intro τ h; have := cost_kit h m; have := h v
      simp only [unlimited,sumListRat,mint,ib_zero]; grind
  | W =>
    refine ⟨none,trivial,?_⟩
    intro I Y hh hy; cases hh with
    | W hz hg he =>
      refine ⟨_,W_pool hm.fresh hy hz hg he,?_⟩
      intro τ h; have := cost_kit h m; have := h v
      simp only [promoted,sumListRat,mint,ib_zero]; grind
  | K =>
    refine ⟨none,trivial,?_⟩
    intro I Y hh hy; cases hh with
    | K hg =>
      refine ⟨_,simple_pool hm.fresh hy .K hg (by decide) _,?_⟩
      intro τ h; have := cost_kit h m; have := h v
      simp only [topOffer,simple,sumListRat,fee,mint,ib_zero]; grind
  | C i =>
    refine ⟨some (m.plain o i),hm.plain hf o,?_⟩
    intro I Y hh hy; cases hh with
    | C hg => exact ⟨_,simple_pool hm.fresh hy .C hg.1 (by decide) _,(pre_C c o i m).pay v⟩
  | one k i =>
    cases k with
    | H =>
      refine ⟨none,trivial,?_⟩
      intro I Y hh hy; cases hh with
      | H hg =>
        refine ⟨_,simple_pool hm.fresh hy .H hg.1 (by decide) _,?_⟩
        intro τ h; have := cost_kit h m; have := h v; have := h i
        simp only [unitOffer,simple,sumListRat,unitBank,fee,↓reduceIte,mint,ib_zero]; grind
    | R =>
      refine ⟨some (m.plain o i),hm.plain hf o,?_⟩
      intro I Y hh hy; cases hh with
      | R hg =>
        refine ⟨_,simple_pool hm.fresh hy .R hg.1 (by decide) _,?_⟩
        intro τ h; have := cost_kit h m; have := h v; have := h i
        have hf := m.plain_fee i o h
        simp only [unitOffer,simple,sumListRat,unitBank,fee,mint,ib_zero,show Stamp.R ≠ Stamp.H by decide,
          ↓reduceIte] at *
        grind
    | U =>
      refine ⟨none,trivial,?_⟩
      intro I Y hh hy; cases hh with
      | X hx =>
        refine ⟨_,X_pool hm.fresh hy hx,?_⟩
        intro τ h; have := cost_kit h m; have := h v
        simp only [conditional,sumListRat,mint,ib_zero]; grind

end Coordinated
