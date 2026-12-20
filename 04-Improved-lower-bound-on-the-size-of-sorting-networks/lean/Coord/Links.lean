module

public import Coord.Stock

/-! # Linking two bases once, including the common-base case -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

namespace Stock
variable {S : Nat} {c : Scope S} {o : Bool} {m : Stock S} {i j : Fin S} {τ : Tax S}

def disj (a b : Fin S) : Guard S := ⟨⟨.site a,.site b,.fixed false⟩,.any⟩
def disj3 (a b d : Fin S) : Guard S := ⟨⟨.site a,.site b,.site d⟩,.any⟩
def linked (a b d : Fin S) : Guard S := ⟨⟨.site a,.site b,.site d⟩,.link⟩

def plain (m : Stock S) (o : Bool) (i : Fin S) := disj i (m.extra o)
def boost (m : Stock S) (o : Bool) (i : Fin S) := disj3 i (m.extra o) (m.lift o)

theorem disj_bit (c : Scope S) (o : Bool) (i j : Fin S) (x : World S) :
    (disj i j).bit c o x = (seed i c o x || seed j c o x) := by
  simp [disj,Guard.bit,Triple.val,Shape.test,seed,Switch.bit]

theorem disj3_bit (c : Scope S) (o : Bool) (i j d : Fin S) (x : World S) :
    (disj3 i j d).bit c o x = (seed i c o x || seed j c o x || seed d c o x) := rfl

theorem linked_bit (c : Scope S) (o : Bool) (i j d : Fin S) (x : World S) :
    (linked i j d).bit c o x = (seed i c o x || (seed j c o x && seed d c o x)) := rfl

theorem disj_fee (i j : Fin S) (τ : Tax S) : fee (disj i j) τ = τ i+τ j := by
  simp only [fee,disj,Triple.touch,Switch.touch,List.append_nil,List.cons_append,List.nil_append,
    sumListRat,Rat.add_zero]

theorem disj3_fee (i j d : Fin S) (τ : Tax S) :
    fee (disj3 i j d) τ = τ i+τ j+τ d := by
  simp only [fee,disj3,Triple.touch,Switch.touch,List.cons_append,List.nil_append,sumListRat]
  grind

theorem linked_fee (i j d : Fin S) (τ : Tax S) :
    fee (linked i j d) τ = τ i+τ j+τ d := disj3_fee i j d τ

theorem legal2 {a b : Fin S} {p q : Rat} (ha : Coin c o a p) (hb : Coin c o b q)
    (hne : p ≠ q) : (disj a b).t.Legal c :=
  ⟨ha.legal,hb.legal,trivial,ha.disjoint hb hne,(fun _ _ h => by cases h),(fun _ _ h => by cases h)⟩

theorem legal3 {a b d : Fin S} {p q r : Rat} (ha : Coin c o a p) (hb : Coin c o b q)
    (hd : Coin c o d r) (hab : (Switch.site a).disjoint (.site b)) (hp : p ≠ r) (hq : q ≠ r) :
    (disj3 a b d).t.Legal c :=
  ⟨ha.legal,hb.legal,hd.legal,hab,ha.disjoint hd hp,hb.disjoint hd hq⟩

theorem Ready.plain (hm : m.Ready c) (hi : Fair c i) (o : Bool) :
    Cone c o i (m.plain o i) := by
  refine ⟨⟨legal2 (hi o) (hm.extra o) (by decide +kernel),trivial,?_,
    by decide +kernel,by decide +kernel⟩,?_⟩
  · simp only [Stock.plain,disj,(hi o).bias,(hm.extra o).bias]; rw [Switch.bias]; decide +kernel
  · intro x; rw [Stock.plain,disj_bit]; exact to_or_left _ _

theorem Ready.boost (hm : m.Ready c) (hi : Fair c i) (o : Bool) :
    (m.boost o i).Fits c o (3/5) ∧ ∀ x, (m.plain o i).bit c o x ≤ (m.boost o i).bit c o x := by
  refine ⟨⟨legal3 (hi o) (hm.extra o) (hm.lift o)
    ((hi o).disjoint (hm.extra o) (by decide +kernel)) (by decide +kernel) (by decide +kernel),
    trivial,?_,by decide +kernel,by decide +kernel⟩,?_⟩
  · simp only [Stock.boost,disj3,(hi o).bias,(hm.extra o).bias,(hm.lift o).bias]; decide +kernel
  · intro x; rw [Stock.boost,Stock.plain,disj_bit,disj3_bit]; exact to_or_left _ _

theorem plain_fee (m : Stock S) (i : Fin S) (o : Bool) (hn : ∀ i, 0 ≤ τ i) :
    fee (m.plain o i) τ ≤ τ i + m.cost τ := by
  have := m.cost_bound hn o; rw [plain,disj_fee]; grind

theorem boost_fee (m : Stock S) (i : Fin S) (o : Bool) (hn : ∀ i, 0 ≤ τ i) :
    fee (m.boost o i) τ ≤ τ i + m.cost τ := by
  have := m.cost_bound hn o; rw [boost,disj3_fee]; grind

theorem linked_ok (hm : m.Ready c) (hi : Fair c i) (hj : Fair c j)
    (he : i ≠ j) (o : Bool) : Cone c o i (linked i j (m.link o)) := by
  have hd : (Switch.site i).disjoint (.site j) := by
    intro k h1 h2; exact he ((List.mem_singleton.mp h1).symm.trans (List.mem_singleton.mp h2))
  refine ⟨⟨legal3 (hi o) (hj o) (hm.link o) hd (by decide +kernel) (by decide +kernel),
    ⟨(hi o).bias,(hj o).bias,(hm.link o).bias⟩,?_,by decide +kernel,by decide +kernel⟩,?_⟩
  · simp only [linked,(hi o).bias,(hj o).bias,(hm.link o).bias]; decide +kernel
  · intro x; rw [linked_bit]; exact to_or_left _ _

theorem Ready.pair (hm : m.Ready c) (hi : Fair c i) (hj : Fair c j) (o : Bool) :
    ∃ G J K, Cone c o i G ∧ Cone c o j J ∧ K.Fits c o (3/4) ∧
      (∀ x, (G.bit c o x || J.bit c o x) ≤ K.bit c o x) ∧
      (∀ τ : Tax S, (∀ k, 0 ≤ τ k) → fee G τ + fee J τ + fee K τ ≤
        3*(τ i + τ j + m.cost τ)) := by
  by_cases he : i = j
  · subst j
    refine ⟨_,_,disj3 i (m.extra o) (m.top o),hm.plain hi o,hm.plain hi o,
      ⟨legal3 (hi o) (hm.extra o) (hm.top o)
        ((hi o).disjoint (hm.extra o) (by decide +kernel)) (by decide +kernel) (by decide +kernel),
        trivial,?_,by decide +kernel,by decide +kernel⟩,?_,?_⟩
    · simp only [disj3,(hi o).bias,(hm.extra o).bias,(hm.top o).bias]; decide +kernel
    · intro x; simp only [Stock.plain,disj3_bit,disj_bit,Bool.or_self]; exact to_or_left _ _
    · intro τ h
      have := h i; have := m.cost_bound h o; have := m.plain_fee i o h
      rw [disj3_fee]; grind
  · have hd : (Switch.site i).disjoint (.site j) := by
      intro k h1 h2; exact he ((List.mem_singleton.mp h1).symm.trans (List.mem_singleton.mp h2))
    refine ⟨_,_,disj i j,linked_ok hm hi hj he o,linked_ok hm hj hi (Ne.symm he) o,
      ⟨⟨(hi o).legal,(hj o).legal,trivial,hd,(fun _ _ h => by cases h),(fun _ _ h => by cases h)⟩,
        trivial,?_,by decide +kernel,by decide +kernel⟩,?_,?_⟩
    · simp only [disj,(hi o).bias,(hj o).bias]; rw [Switch.bias]; decide +kernel
    · intro x; simp only [linked_bit,disj_bit]
      cases seed i c o x <;> cases seed j c o x <;> cases seed (m.link o) c o x <;> decide
    · intro τ h
      have := m.cost_bound h o; have := m.cost_nn h
      rw [linked_fee,linked_fee,disj_fee]; grind

end Stock
end Coordinated
