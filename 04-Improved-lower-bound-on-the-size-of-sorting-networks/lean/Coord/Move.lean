module

public import Coord.Requests

/-! # Propagation of future demands across a contact -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

/-!
Only the four new demands are provided by the continuation. The old
demands depend on those, while the new cells may depend on the old
cells. The extension part of a Jump quantifies over every simultaneous
legal assignment to the new cells.
-/

def Result {S : Nat} (c : Scope S) (o : Bool) (a : Bank S) (A B : Cell S)
    (l u d f : Task S) (ql qu qd qf : Request S) : Prop :=
  ∃ L U D F, gives c o l ql L ∧ gives c o u qu U ∧
    gives c o d qd D ∧ gives c o f qf F ∧ Jump A B L U D F a

def Move {S : Nat} (c : Scope S) (o : Bool) (a : Bank S) (h k l u d f : Task S) : Prop :=
  ∀ {ql qu qd qf}, need c o l ql → need c o u qu → need c o d qd → need c o f qf →
    ∃ qh qk, need c o h qh ∧ need c o k qk ∧
      ∀ {A B}, gives c o h qh A → gives c o k qk B →
        Result c.next o a A B l u d f ql qu qd qf

variable {S : Nat} {c : Scope S} {o : Bool} {a : Bank S}
variable {h k l u d f : Task S} {ql qu qd qf : Request S}
variable {A B L U D F : Cell S} {z : Rat} {r : List (Fin S)}

theorem Result.mk (hl : gives c o l ql L) (hu : gives c o u qu U)
    (hd : gives c o d qd D) (hf : gives c o f qf F) (hp : Play A B L U D F r z)
    (ha : Funds A B L U D F r z a) : Result c o a A B l u d f ql qu qd qf :=
  ⟨L,U,D,F,hl,hu,hd,hf,hp.jump ha⟩

theorem Result.exchange (h0 : Result c o a A B l u d f ql qu qd qf) :
    Result c o a B A l u f d ql qu qf qd := by
  obtain ⟨L,U,D,F,h1,h2,h3,h4,h5⟩ := h0
  exact ⟨L,U,F,D,h1,h2,h4,h3,h5.exchange⟩

theorem Move.exchange (h0 : Move c o a h k l u d f) : Move c o a k h l u f d := by
  intro ql qu qf qd h1 h2 h3 h4
  obtain ⟨qh,qk,h5,h6,h7⟩ := h0 h1 h2 h4 h3
  exact ⟨qk,qh,h6,h5,fun hb ha => (h7 ha hb).exchange⟩

variable {m : Stock S} {v : Fin S}

theorem cost_fresh {τ : Tax S} (hn : ∀ i, 0 ≤ τ i) (m : Stock S) :
    τ m.fresh ≤ m.cost τ := (m.cost_bound hn false).1

theorem cost_kit {τ : Tax S} (hn : ∀ i, 0 ≤ τ i) (m : Stock S) :
    0 ≤ m.cost τ ∧ 0 ≤ τ m.fresh ∧ τ m.fresh ≤ m.cost τ :=
  ⟨m.cost_nn hn,hn _,cost_fresh hn m⟩

theorem no_need {q : Request S} {a : Task S} (h : need c o a q) (ha : ∀ r, need c o a r → r=none) :
    q = none := ha q h

namespace Moves
open Plays

theorem FF (c : Scope S) (o : Bool) (m : Stock S) (v : Fin S) :
    Move c o (mint m v false) .free .free (.pair false) .null .null .null := by
  intro ql qu qd qf hl hu hd hf
  simp only [need] at hl hu hd hf
  subst ql qu qd qf
  refine ⟨none,none,rfl,rfl,?_⟩
  intro A B ha hb
  cases ha; cases hb
  refine Result.mk (.pair false) .null .null .null Plays.FF ?_
  intro τ hn
  have := cost_kit hn m; have := hn v
  simp only [Cell.reserve,sumListRat,mint,ib_zero]; grind

theorem FZ (c : Scope S) (o : Bool) (m : Stock S) (v : Fin S) :
    Move c o (mint m v false) .free .done (.due true .A) (.due false .A) .null .null := by
  intro ql qu qd qf hl hu hd hf
  simp only [need,Job.need] at hl hu hd hf
  cases ql <;> cases qu <;> try contradiction
  subst qd qf
  refine ⟨none,none,rfl,rfl,?_⟩
  intro A B ha hb
  cases ha; cases hb with
  | @done Y hy =>
    refine Result.mk (Job.gives.low (.A hy.next.neg)) (Job.gives.high (.A hy.next))
      .null .null (Plays.FZ Y) ?_
    intro τ hn
    have := cost_kit hn m; have := hn v
    simp only [Cell.reserve,sumListRat,unlimited,mint,ib_zero]; grind

theorem opposite_pairs (hr : m.Ready c) (o : Bool) (v : Fin S) :
    Move c o (mint m v false) (.pair false) (.pair true) .done .done .done .done := by
  intro ql qu qd qf hl hu hd hf
  simp only [need] at hl hu hd hf
  subst ql qu qd qf
  refine ⟨none,none,rfl,rfl,?_⟩
  intro A B ha hb
  cases ha; cases hb
  obtain ⟨W,Z,U,L,h1,h2,h3,h4,hp⟩ := pairOpp hr.fresh o
  refine Result.mk (.done h1) (.done h2) (.done h3) (.done h4) hp ?_
  intro τ hn
  have := cost_kit hn m; have := hn v
  simp only [Cell.reserve,sumListRat,mint,ib_zero]; grind

theorem PF (m : Stock S) (o : Bool) (v : Fin S) :
    Move c o (mint m v false) (.pair false) .free (.due true (.C v)) .done
      (.due false (.one .R v)) .null := by
  intro ql qu qd qf hl hu hd hf
  simp only [need] at hu hf; subst qu qf
  obtain ⟨G,rfl,hg⟩ := hl.low.cone
  have h := hd.high
  cases qd with
  | none => contradiction
  | some J =>
    change Cone c o v J at h
    refine ⟨none,none,rfl,rfl,?_⟩
    intro A B ha hb
    cases ha; cases hb
    have le : ∀ x, (!G.bit c (!o) x) ≤ J.bit c o x := by
      have hb := hg.flip.2; rw [bit_back] at hb
      exact fun x => bool_le_chain (hb x) (h.2 x)
    have hp := Plays.PF (coneBank v G) (unitBank .R v J) J.t.touch le h.1.exact
    refine Result.mk (Job.gives.low (Job.gives.C hg).next) (.done h.1.good.next)
      (Job.gives.high (Job.gives.R h).next) .null hp ?_
    intro τ hn
    have := hn v; have := m.cost_nn hn; have := fee_nn G hn; have := fee_nn J hn
    simp only [Cell.reserve,coneOffer,unitOffer,simple,coneBank,unitBank,fee,mint,ib_zero,
      show Stamp.R ≠ Stamp.H by decide,↓reduceIte] at *
    grind

theorem PP (m : Stock S) (o : Bool) (v : Fin S) :
    Move c o (mint m v false) (.pair false) (.pair false) (.due true (.C v)) .done
      (.due false (.one .H v)) (.due false (.one .H v)) := by
  intro ql qu qd qf hl hu hd hf
  simp only [need] at hu; subst qu
  obtain ⟨G,rfl,hg⟩ := hl.low.cone
  have h1 := hd.high; have h2 := hf.high
  cases qd <;> cases qf <;> try contradiction
  refine ⟨none,none,rfl,rfl,?_⟩
  intro A B ha hb
  cases ha; cases hb
  have hp := Plays.PP (coneBank v G) (unitBank .H v G.dual) G.dual.t.touch hg.flip.1.exact
  have e : (fun x => !G.dual.bit c o x) = G.bit c (!o) := by
    funext x; simp only [bit_back,Bool.not_not]
  rw [e] at hp
  refine Result.mk (Job.gives.low (Job.gives.C hg).next) (.done hg.flip.1.good.next)
    (Job.gives.high (Job.gives.H hg.flip).next) (Job.gives.high (Job.gives.H hg.flip).next) hp ?_
  intro τ hn
  have := hn v; have := m.cost_nn hn; have hh := fee_nn G hn
  simp only [Cell.reserve,coneOffer,unitOffer,simple,coneBank,unitBank,mint,ib_zero,
    ↓reduceIte,Guard.dual,Triple.touch_dual,fee] at *
  grind

theorem PZ (hr : m.Ready c) (o : Bool) (v : Fin S) :
    Move c o (mint m v false) (.pair false) .done .done .done
      (.due false (.one .U v)) .null := by
  intro ql qu qd qf hl hu hd hf
  simp only [need] at hl hu hf; subst ql qu qf
  have h := hd.high
  refine ⟨none,none,rfl,rfl,?_⟩
  intro A B ha hb
  cases ha; cases hb with
  | @done Y hy =>
    cases qd with
    | none =>
      obtain ⟨W,Z,hw,hz,hp⟩ := Plays.pair_X hr.fresh hy
      refine Result.mk (.done hw) (.done hz)
        (Job.gives.high (.X (Private.birth hr.fresh hy))) .null hp ?_
      intro τ hn
      have := cost_kit hn m; have := hn v
      simp only [Cell.reserve,conditional,sumListRat,mint,ib_zero]; grind
    | some J =>
      change Cone c o v J at h
      obtain ⟨W,Z,hw,hz,hp⟩ := Plays.pair_T hr.fresh hy h.1 (unitBank .U v J)
      refine Result.mk (.done hw) (.done hz) (Job.gives.high (Job.gives.T h).next) .null hp ?_
      intro τ hn
      have := cost_kit hn m; have := hn v; have hh := fee_nn J hn
      simp only [Cell.reserve,unitOffer,simple,unitBank,sumListRat,mint,ib_zero,fee,
        show Stamp.U ≠ Stamp.H by decide,↓reduceIte] at *
      grind

end Moves
end Coordinated
