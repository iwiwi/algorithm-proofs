module

public import Coord.Other

/-! # A cut pays for at most two generations of marked promises -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

namespace Moves
open Plays

variable {S : Nat} {c : Scope S} {o : Bool} {m : Stock S} {v i j : Fin S}

theorem solid (c : Scope S) (o b : Bool) :
    gives c o .done none (Plays.solid b) := .done (Good.const _ _ _)

theorem fault_nn (k : Bool) (τ : Tax S) : 1000 ≤ (marked k).reserve τ := by
  simp only [marked,simple]; cases k <;> decide +kernel

theorem marked_fresh (m : Stock S) (o : Bool) (v : Fin S) (k : Bool) :
    Move c o (mint m v false) (.due false (.marked k)) .free .done .done .null .null := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hu hd hq; subst ql qu qd qf
  refine ⟨none,none,trivial,rfl,?_⟩
  intro A B ha hb; cases hb
  obtain ⟨I,rfl,hI⟩ := ha.high; cases hI
  refine Result.mk (solid _ _ _) (solid _ _ _) .null .null (abandon_free (marked k)) ?_
  intro τ hn
  have := fault_nn k τ; have := mint_nn m v false hn
  simp only [Plays.solid,Cell.reserve,sumListRat]; grind

theorem marked_pool (m : Stock S) (o : Bool) (v : Fin S) (k : Bool) :
    Move c o (mint m v false) (.due false (.marked k)) .done .done .done .null .null := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hu hd hq; subst ql qu qd qf
  refine ⟨none,none,trivial,rfl,?_⟩
  intro A B ha hb
  obtain ⟨I,rfl,hI⟩ := ha.high; cases hI
  cases hb with
  | @done Y hy =>
    refine Result.mk (.done hy.next) (solid _ _ _) .null .null (abandon_pool (marked k) Y) ?_
    intro τ hn
    have := fault_nn k τ; have := mint_nn m v false hn
    simp only [Plays.solid,Cell.reserve,sumListRat]; grind

theorem marked_low (m : Stock S) (o : Bool) (v : Fin S) (k : Bool) :
    Move c o (mint m v false) (.due false (.marked k)) (.pair false) .done .done .null .done := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hu hd hq; subst ql qu qd qf
  refine ⟨none,none,trivial,rfl,?_⟩
  intro A B ha hb; cases hb
  obtain ⟨I,rfl,hI⟩ := ha.high; cases hI
  refine Result.mk (solid _ _ _) (solid _ _ _) .null (solid _ _ _) (abandon_pair (marked k)) ?_
  intro τ hn
  have := fault_nn k τ; have := mint_nn m v false hn
  simp only [Plays.solid,Cell.reserve,sumListRat]; grind

theorem marked_high (hm : m.Ready c) (hv : Fair c v) (o k : Bool) :
    Move c o (mint m v false) (.due false (.marked k)) (.pair true)
      .done .done .null (.due true (.one .H v)) := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hu hd; subst ql qu qd
  have hx := hq.low; cases qf <;> try contradiction
  refine ⟨none,none,trivial,rfl,?_⟩
  intro A B ha hb; cases hb
  obtain ⟨I,rfl,hI⟩ := ha.high; cases hI
  have hg := hm.plain hv o
  have hp := transfer_cut (marked k) ((m.plain o v).bit c o) (unitBank .H v (m.plain o v).dual)
    (U:=Plays.solid true) (fun x z l hz => hz)
  refine Result.mk (.done hg.1.good.next) (solid _ _ _) .null (low_H hg) hp ?_
  intro τ hn
  have := fault_nn k τ; have := m.cost_nn hn; have := hn v; have := m.plain_fee v o hn
  simp only [Plays.solid,Cell.reserve,simple,unitBank,fee_dual,↓reduceIte,sumListRat,mint,ib_zero,ε]; grind

theorem marked_due {a : Job S} (hm : m.Ready c) (hf : a.Fair c) (v : Fin S) (o k b : Bool) :
    Move c o (mint m v false) (.due false (.marked k)) (.due b a) .done .done .null .null := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hu hd hq; subst ql qu qd qf
  refine ⟨none,_,trivial,show need c o (.due b a) (a.call m (sign o b)) from hf.call hm _,?_⟩
  intro A B ha hb
  obtain ⟨I,rfl,hI⟩ := ha.high; cases hI
  cases hb with
  | @due _ _ _ J hj =>
    refine Result.mk (solid _ _ _) (solid _ _ _) .null .null (abandon_due (marked k) J b) ?_
    intro τ hn
    have := fault_nn k τ; have := m.cost_nn hn; have := hn v; have := hj.reserve hm hf hn
    simp only [Plays.solid,Cell.reserve,sumListRat,mint,ib_zero,ε]; grind

theorem marked_C {a : Job S} (hm : m.Ready c) (hf : a.Fair c) (v : Fin S) (o : Bool) :
    Move c o (mint m v false) (.due false (.marked false)) (.due false a) .done
      (.due false (.marked true)) .null .null := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hd hq; subst ql qd qf
  have h0 := hu.high; cases qu <;> try contradiction
  refine ⟨none,_,trivial,(hf.call hm o).high,?_⟩
  intro A B ha hb
  obtain ⟨I,rfl,hI⟩ := ha.high; cases hI
  obtain ⟨J,rfl,hJ⟩ := hb.high
  refine Result.mk (solid _ _ _) (Job.gives.high (.fault true)) .null .null (cut _ _ true) ?_
  intro τ hn
  have := m.cost_nn hn; have := hn v; have := hJ.reserve hm hf hn
  simp only [Plays.solid,Cell.reserve,sumListRat,mint,ib_zero,ε,marked,simple,↓reduceIte,Bool.false_eq_true]; grind

theorem cut_one (hm : m.Ready c) (hi : Fair c i) (hj : Fair c j) (v : Fin S)
    (o : Bool) (a b : Stamp) :
    Move c o (mint m v true) (.due false (.one a i)) (.due false (.one b j)) .done
      (.due false (.marked false)) .null .null := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hd hq; subst ql qd qf
  have h0 := hu.high; cases qu <;> try contradiction
  have h1 : (Job.one a i).Fair c := hi; have h2 : (Job.one b j).Fair c := hj
  refine ⟨_,_,(h1.call hm o).high,(h2.call hm o).high,?_⟩
  intro A B ha hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  obtain ⟨J,rfl,hJ⟩ := hb.high
  refine Result.mk (solid _ _ _) (Job.gives.high (.fault false)) .null .null (cut _ _ false) ?_
  intro τ hn
  have := m.cost_nn hn; have := hn v
  have := hI.reserve hm h1 hn; have := hJ.reserve hm h2 hn
  simp only [Plays.solid,Cell.reserve,sumListRat,mint,ib_one,ε,marked,simple,↓reduceIte,Bool.false_eq_true]; grind

theorem cut_pair (hm : m.Ready c) (hi : Fair c i) (hv : Fair c v) (o : Bool) (a : Stamp) :
    Move c o (mint m v true) (.due false (.one a i)) (.pair true) .done
      (.due false (.marked false)) .null (.due true (.one .H v)) := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hd; subst ql qd
  have h0 := hu.high; have hx := hq.low; cases qu <;> cases qf <;> try contradiction
  have h1 : (Job.one a i).Fair c := hi
  refine ⟨_,none,(h1.call hm o).high,rfl,?_⟩
  intro A B ha hb; cases hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  have hg := hm.plain hv o
  have hp := transfer_cut I ((m.plain o v).bit c o) (unitBank .H v (m.plain o v).dual)
    (U:=.due false (marked false)) (fun x z l hz => hz rfl)
  refine Result.mk (.done hg.1.good.next) (Job.gives.high (.fault false)) .null (low_H hg) hp ?_
  intro τ hn
  have := hI.reserve hm h1 hn; have := m.cost_nn hn; have := hn v; have := m.plain_fee v o hn
  simp only [Cell.reserve,marked,simple,unitBank,fee_dual,↓reduceIte,Bool.false_eq_true,
    sumListRat,mint,ib_one,ε]; grind

end Moves
end Coordinated
