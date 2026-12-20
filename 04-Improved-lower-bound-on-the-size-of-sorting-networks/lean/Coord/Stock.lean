module

public import Coord.TwoHigh
public import Coord.Jump

/-! # Base bits and the auxiliary coins at one contact -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

variable {S : Nat} {c : Scope S} {o : Bool} {J : Guard S} {i j : Fin S} {p q : Rat}

def seed (i : Fin S) (c : Scope S) (o : Bool) := (Switch.site i).bit c o
def fee (J : Guard S) (τ : Tax S) := sumListRat τ J.t.touch

theorem seed_next (i : Fin S) (c : Scope S) (o : Bool) : seed i c.next o = seed i c o := rfl

theorem seed_flip (i : Fin S) (c : Scope S) (o : Bool) :
    seed i c (!o) = fun x => !seed i c o x := Switch.bit_dual c o (.site i)

theorem fee_nn (J : Guard S) {τ : Tax S} (h : ∀ i, 0 ≤ τ i) : 0 ≤ fee J τ :=
  list_sum_nn h _

theorem fee_dual (J : Guard S) : fee J.dual = fee J := by
  funext τ; simp only [Guard.dual,fee,Triple.touch_dual]

theorem fee_bound (J : Guard S) {τ : Tax S} (h : ∀ i, 0 ≤ τ i ∧ τ i ≤ 100000) :
    fee J τ ≤ 300000 := by
  have he (a : Switch S) : sumListRat τ a.touch ≤ 100000 := by
    cases a with
    | fixed => exact (show (0:Rat) ≤ 100000 by decide +kernel)
    | site i => simp only [Switch.touch,sumListRat,Rat.add_zero]; exact (h i).2
  have := he J.t.a; have := he J.t.b; have := he J.t.e
  simp only [fee,Triple.touch,sumListRat_append]; grind

structure Coin (c : Scope S) (o : Bool) (i : Fin S) (p : Rat) : Prop where
  legal : (Switch.site i).legal c
  bias : (Switch.site i).bias c o = p

def Fair (c : Scope S) (i : Fin S) := ∀ o : Bool, Coin c o i (1/2)

theorem Coin.disjoint (ha : Coin c o i p) (hb : Coin c o j q) (he : p ≠ q) :
    (Switch.site i).disjoint (.site j) := by
  intro w h1 h2
  have hh := (List.mem_singleton.mp h1).symm.trans (List.mem_singleton.mp h2)
  subst j
  exact he (ha.bias.symm.trans hb.bias)

theorem Coin.alpha (ha : Coin c o i p) : Exact (seed i c o) [i] p := by
  intro μ hm hu; exact (ha.legal.bit_mass o hm hu).trans ha.bias

theorem Coin.next (ha : Coin c o i p) : Coin c.next o i p := ⟨ha.legal.next,ha.bias⟩

theorem Fair.next (h : Fair c i) : Fair c.next i := fun o => (h o).next

theorem Fair.good (h : Fair c i) (o : Bool) : Good c o (seed i c o) := (h o).legal.good o

def Cone (c : Scope S) (o : Bool) (i : Fin S) (J : Guard S) :=
  J.Fits c o s ∧ ∀ x, seed i c o x ≤ J.bit c o x

def Inner (c : Scope S) (o : Bool) (i : Fin S) (J : Guard S) :=
  J.Fits c o g ∧ ∀ x, J.bit c o x ≤ seed i c o x

theorem Cone.next (h : Cone c o i J) : Cone c.next o i J :=
  ⟨h.1.next,by rw [seed_next,Guard.bit_next]; exact h.2⟩

theorem Inner.next (h : Inner c o i J) : Inner c.next o i J :=
  ⟨h.1.next,by rw [seed_next,Guard.bit_next]; exact h.2⟩

theorem Cone.dual (h : Cone c o i J) : Inner c (!o) i J.dual := by
  constructor
  · rw [show g = 1-s by decide +kernel]; exact h.1.dual
  · rw [seed_flip,Guard.bit_flip]; intro x
    have h1 := h.2 x
    revert h1; dsimp only; cases seed i c o x <;> cases J.bit c o x <;> decide

theorem Cone.flip (h : Cone c (!o) i J) : Inner c o i J.dual := by
  simpa only [Bool.not_not] using h.dual

theorem bit_back (c : Scope S) (o : Bool) (J : Guard S) :
    J.dual.bit c o = fun x => !J.bit c (!o) x := by
  simpa only [Bool.not_not] using J.bit_flip c (!o)

def Scope.complete (c : Scope S) := ∀ i k, c.bits i = some k → i.val < c.size

theorem Switch.legal.back {a : Switch S} (ha : a.legal c.next) (hc : c.complete) : a.legal c := by
  cases a with
  | fixed => trivial
  | site i =>
    obtain ⟨_,k,hk,h1,h2⟩ := ha
    exact ⟨hc i k hk,k,hk,h1,h2⟩

theorem Guard.Fits.back (ha : J.Fits c.next o p) (hc : c.complete) : J.Fits c o p := by
  have h := ha.legal
  exact ⟨⟨h.a.back hc,h.b.back hc,h.e.back hc,h.ab,h.ae,h.be⟩,ha.rule,ha.mean,ha.pos,ha.small⟩

theorem Cone.back (h : Cone c.next o i J) (hc : c.complete) : Cone c o i J := by
  refine ⟨h.1.back hc,?_⟩; simpa only [seed_next,Guard.bit_next] using h.2

structure Stock (S : Nat) where
  fresh : Fin S
  extra : Bool → Fin S
  link : Bool → Fin S
  top : Bool → Fin S
  lift : Bool → Fin S

namespace Stock

variable {m : Stock S}

def partialCost (m : Stock S) (τ : Tax S) (o : Bool) : Rat :=
  τ (m.extra o) + τ (m.link o) + τ (m.top o) + τ (m.lift o)

def cost (m : Stock S) (τ : Tax S) : Rat :=
  τ m.fresh + m.partialCost τ false + m.partialCost τ true

structure Ready (m : Stock S) (c : Scope S) : Prop where
  fresh : c.fresh m.fresh
  closed : c.complete
  extra : ∀ o, Coin c o (m.extra o) (66/1000)
  link : ∀ o, Coin c o (m.link o) (132/1000)
  top : ∀ o, Coin c o (m.top o) (217/467)
  lift : ∀ o, Coin c o (m.lift o) (67/467)

theorem cost_bound (m : Stock S) {τ : Tax S} (h : ∀ i, 0 ≤ τ i) (o : Bool) :
    τ m.fresh ≤ m.cost τ ∧ m.partialCost τ o ≤ m.cost τ ∧
    τ (m.extra o) ≤ m.cost τ ∧ τ (m.link o) ≤ m.cost τ ∧
    τ (m.top o) + τ (m.extra o) ≤ m.cost τ ∧ τ (m.lift o) + τ (m.extra o) ≤ m.cost τ := by
  have := h m.fresh
  have ha (u : Bool) : 0 ≤ τ (m.extra u) ∧ 0 ≤ τ (m.link u) ∧ 0 ≤ τ (m.top u) ∧ 0 ≤ τ (m.lift u) :=
    ⟨h _,h _,h _,h _⟩
  have := ha false; have := ha true
  cases o <;> simp only [cost,partialCost] <;> grind

theorem cost_nn (m : Stock S) {τ : Tax S} (h : ∀ i, 0 ≤ τ i) : 0 ≤ m.cost τ :=
  Rat.le_trans (h _) (m.cost_bound h false).1

end Stock
end Coordinated
