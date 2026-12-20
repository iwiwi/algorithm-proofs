module

public import Coord.Sharing

/-! # Contacts of arbitrary and promoted promises with a simple guard -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

namespace Moves
open Plays
variable {S : Nat} {c : Scope S} {o : Bool} {m : Stock S} {v i : Fin S}

theorem A_one (hm : m.Ready c) (hi : Fair c i) (o : Bool) (v : Fin S) (k : Stamp) :
    Move c o (mint m v false) (.due false .A) (.due false (.one k i)) .done (.due false .W)
      .null .null := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hd hq; subst ql qd qf
  have h0 := hu.high; cases qu <;> try contradiction
  have hg := hm.plain hi o
  refine ⟨none,_,trivial,(request_one k hg).high,?_⟩
  intro A B ha hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  obtain ⟨R,rfl,hR⟩ := hb.high
  obtain ⟨G,rfl,_,hle,hh⟩ := hR.default_one hm hi
  cases hI with
  | A hy =>
    obtain ⟨Z,hz⟩ := raise_bit hm.fresh hg.1 hy
    have hp := promote_one hg.1 hz k.tag k.one (unitBank k i G) hle
    have hw := Job.gives.W hz.good hg.1.next (by rw [Guard.bit_next]; exact hz.guard)
    refine Result.mk (.done hg.1.good.next) hw.high .null .null hp ?_
    intro τ hn
    have h1 := hh τ hn
    have := fee_nn G hn; have := cost_kit hn m; have := hn v
    have h2 : 2*fee (m.plain o i) τ ≤ unitBank k i G τ + 20*m.cost τ := by
      have := hn i; have := m.plain_fee i o hn; have := fee_nn (m.plain o i) hn
      change fee G τ + _ ≤ unitBank k i G τ + _ at h1
      unfold unitBank at *
      split <;> grind
    simp only [Cell.reserve,unlimited,promoted,unitOffer,simple,sumListRat,mint,ib_zero]
    unfold fee at *; grind

theorem W_one (hm : m.Ready c) (hi : Fair c i) (o : Bool) (v : Fin S) (k : Stamp) :
    Move c o (mint m v false) (.due false .W) (.due false (.one k i)) .done .done .null .null := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hu hd hq; subst ql qu qd qf
  have hg := hm.plain hi o
  refine ⟨none,_,trivial,(request_one k hg).high,?_⟩
  intro A B ha hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  obtain ⟨R,rfl,hR⟩ := hb.high
  obtain ⟨G,rfl,_,hle,hh⟩ := hR.default_one hm hi
  cases hI with
  | W hy hj he =>
    obtain ⟨Z,hz⟩ := raise_bit hm.fresh hg.1 hy
    have hp := W_simple hj he hg.1 hz k.tag (unitBank k i G) hle (.inl ⟨k.one,rfl⟩)
    refine Result.mk (.done hg.1.good.next) (.done hz.good) .null .null hp ?_
    intro τ hn
    have h1 := hh τ hn
    have := fee_nn G hn; have := cost_kit hn m; have := hn v
    simp only [Cell.reserve,promoted,simple,unitOffer,sumListRat,sumListRat_append,mint,ib_zero] at h1 ⊢
    unfold fee at *; grind

theorem W_C (hm : m.Ready c) (hi : Fair c i) (o : Bool) (v : Fin S) :
    Move c o (mint m v false) (.due false .W) (.due false (.C i)) .done .done .null .null := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hu hd hq; subst ql qu qd qf
  have hg := hm.plain hi o
  have hr : Job.need c o (.C i) (some (m.plain o i)) := hg
  refine ⟨none,_,trivial,hr.high,?_⟩
  intro A B ha hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  obtain ⟨R,rfl,hR⟩ := hb.high
  cases hR
  cases hI with
  | W hy hj he =>
    obtain ⟨hb,hle⟩ := hm.boost hi o
    obtain ⟨Z,hz⟩ := raise_bit hm.fresh hb hy
    have hp := W_simple hj he hb hz .C (coneBank i (m.plain o i)) hle (.inr ⟨rfl,rfl⟩)
    refine Result.mk (.done hb.good.next) (.done hz.good) .null .null hp ?_
    intro τ hn
    have := cost_kit hn m; have := hn v; have := hn i
    have := m.plain_fee i o hn; have := m.boost_fee i o hn
    simp only [Cell.reserve,promoted,simple,coneOffer,coneBank,sumListRat,sumListRat_append,mint,ib_zero]
    unfold fee at *; grind

end Moves
end Coordinated
