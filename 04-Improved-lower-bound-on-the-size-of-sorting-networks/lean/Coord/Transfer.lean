module

public import Coord.Standard

/-! # Transfers across an upper endpoint -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

namespace Moves
open Plays

variable {S : Nat} {c : Scope S} {o : Bool} {m : Stock S} {v i : Fin S}
variable {j k : Job S} {a b : Simple} {I : Offer S}

inductive Plain : Job S → Simple → Prop
  | one (k : Stamp) (i : Fin S) : Plain (.one k i) k.tag
  | C (i : Fin S) : Plain (.C i) .C
  | K : Plain .K .K

theorem Plain.info (h : Plain j a) (hm : m.Ready c) (hf : j.Fair c)
    (hI : j.gives c o (j.call m o) I) :
    ∃ (G : Guard S) (r : Bank S), I = simple a (G.bit c o) r ∧ G.Fits c o a.bias ∧ Prepaid m I G.t.touch := by
  cases h with
  | K =>
    cases hI with
    | @K G hg =>
      refine ⟨G,fee G,rfl,hg,?_⟩
      intro τ hn; have := m.cost_nn hn; simp only [topOffer,simple,fee]; grind
  | C i =>
    cases hI with
    | C hj => exact ⟨_,_,rfl,hj.1,pre_C _ _ _ _⟩
  | one k i =>
    obtain ⟨A,rfl,hA,_,hh⟩ := Job.gives.default_one (k:=k) hm hf hI
    refine ⟨A,_,rfl,hA,?_⟩
    intro τ hn
    have := hh τ hn; have := fee_nn (m.plain o i) hn
    grind

theorem different (hm : m.Ready c) (hf : j.Fair c) (hg : k.Fair c) (o : Bool) (v : Fin S)
    (h1 : Plain j a) (h2 : Plain k b) (hd : b.deg < a.deg) :
    Move c o (mint m v false) (.due false j) (.due false k) .done .done .null .null := by
  intro ql qu qd qf hl hu hu' hq
  simp only [need] at hl hu hu' hq; subst ql qu qd qf
  refine ⟨_,_,(hf.call hm o).high,(hg.call hm o).high,?_⟩
  intro A B ha hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  obtain ⟨J,rfl,hJ⟩ := hb.high
  obtain ⟨G,r,rfl,h3,h4⟩ := h1.info hm hf hI
  obtain ⟨H,t,rfl,h5,h6⟩ := h2.info hm hg hJ
  obtain ⟨Z,h7,hp⟩ := Plays.separate hm.fresh a b hd h3 h5 r t
  exact Result.mk (.done h5.good.next) (.done h7) .null .null hp
    (h4.both h6 v false (H.bit c o) Z)

theorem low_H {G : Guard S} (hg : Cone c o v G) :
    gives c.next o (.due true (.one .H v)) none
      (.due true (simple .H (fun x => !G.bit c o x) (unitBank .H v G.dual))) := by
  have h := Job.gives.low (Job.gives.H hg.dual).next
  simpa only [unitOffer,Stamp.tag,Guard.bit_flip] using h

theorem tall (hm : m.Ready c) (hf : j.Fair c) (hv : Fair c v) (o : Bool)
    (h1 : Plain j a) (hd : a.degreeOne = false) :
    Move c o (mint m v false) (.due false j) (.pair true) .done .done .null
      (.due true (.one .H v)) := by
  intro ql qu qd qf hl hu hu' hq
  simp only [need] at hl hu hu'; subst ql qu qd
  have hx := hq.low; cases qf <;> try contradiction
  refine ⟨_,none,(hf.call hm o).high,rfl,?_⟩
  intro A B ha hb; cases hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  obtain ⟨G,r,rfl,h3,h4⟩ := h1.info hm hf hI
  have hg := hm.plain hv o
  obtain ⟨Z,h5,hp⟩ := settle_simple hm.fresh a hd h3 hg.1 r (unitBank .H v (m.plain o v).dual)
  refine Result.mk (.done hg.1.good.next) (.done h5) .null (low_H hg) hp ?_
  intro τ hn
  have h6 := h4 τ hn; have := m.plain_fee v o hn; have := cost_kit hn m; have := hn v
  simp only [Cell.reserve,simple,unitBank,fee_dual,↓reduceIte,sumListRat,sumListRat_append,mint,ib_zero]
  simp only [simple] at h6; unfold fee at *; grind

theorem A_pair (hm : m.Ready c) (hv : Fair c v) (o : Bool) :
    Move c o (mint m v false) (.due false .A) (.pair true) .done (.due false .W) .null
      (.due true (.one .H v)) := by
  intro ql qu qd qf hl hu hu' hq
  simp only [need] at hl hu'; subst ql qd
  have hx := hq.low; have hy := hu.high
  cases qu <;> cases qf <;> try contradiction
  refine ⟨none,none,trivial,rfl,?_⟩
  intro A B ha hb; cases hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  cases hI with
  | A hy =>
    have hg := hm.plain hv o
    obtain ⟨Z,hz⟩ := raise_bit hm.fresh hg.1 hy
    have hp := promote_pair hg.1 hz (unitBank .H v (m.plain o v).dual)
    have hw := Job.gives.W hz.good hg.1.next (by rw [Guard.bit_next]; exact hz.guard)
    refine Result.mk (.done hg.1.good.next) hw.high .null (low_H hg) hp ?_
    intro τ hn
    have := m.plain_fee v o hn; have := cost_kit hn m; have := hn v
    simp only [Cell.reserve,simple,promoted,unlimited,unitBank,fee_dual,↓reduceIte,sumListRat,mint,ib_zero]
    unfold fee at *; grind

theorem W_pair (hm : m.Ready c) (hv : Fair c v) (o : Bool) :
    Move c o (mint m v false) (.due false .W) (.pair true) .done .done .null
      (.due true (.one .H v)) := by
  intro ql qu qd qf hl hu hu' hq
  simp only [need] at hl hu hu'; subst ql qu qd
  have hx := hq.low; cases qf <;> try contradiction
  refine ⟨none,none,trivial,rfl,?_⟩
  intro A B ha hb; cases hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  cases hI with
  | W hy hh he =>
    have hg := hm.plain hv o
    obtain ⟨Z,hz⟩ := raise_bit hm.fresh hg.1 hy
    have hp := Plays.W_pair hh he hg.1 hz (unitBank .H v (m.plain o v).dual)
    refine Result.mk (.done hg.1.good.next) (.done hz.good) .null (low_H hg) hp ?_
    intro τ hn
    have := m.plain_fee v o hn; have := cost_kit hn m; have := hn v
    simp only [Cell.reserve,simple,promoted,unitBank,fee_dual,↓reduceIte,sumListRat,
      sumListRat_append,mint,ib_zero]
    unfold fee at *; grind

end Moves
end Coordinated
