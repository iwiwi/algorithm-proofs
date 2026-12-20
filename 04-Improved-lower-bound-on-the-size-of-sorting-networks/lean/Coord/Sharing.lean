module

public import Coord.Transfer

/-! # Passing a joint request backward through a degree-one contact -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

namespace Moves
open Plays

variable {S : Nat} {c : Scope S} {o : Bool} {m : Stock S} {v i j : Fin S}
variable {k : Stamp} {I : Offer S} {G : Guard S}

/-- Any predecessor of the requested C can borrow at most two copies
of the support of that C. -/
theorem unit_req (hg : Cone c o i G)
    (h : Job.gives c o (.one k i) (ask k G) I) :
    I.deg = 1 ∧ (∀ x, I.fire x ≤ G.bit c o x) ∧
    (∀ τ : Tax S, (∀ i, 0 ≤ τ i) → 1000*τ i-2*fee G τ ≤ I.reserve τ) := by
  obtain ⟨A,rfl,_,_,h2,h3⟩ := h.one_view hg
  refine ⟨(Simple.one k.one).1,h3,?_⟩
  intro τ hn
  change _ ≤ unitBank k i A τ
  have := fee_nn G hn; have := fee_nn A hn
  unfold unitBank
  split
  · grind
  · next h => rw [h2 h]; grind

theorem forward (m : Stock S) (o : Bool) (k : Stamp) (v : Fin S) :
    Move c o (mint m v false) (.due false (.one k v)) (.pair true) .done
      (.due false (.C v)) .null (.due true (.one .H v)) := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hd; subst ql qd
  obtain ⟨G,rfl,hg⟩ := hu.high.cone
  have h0 := hq.low; cases qf <;> try contradiction
  refine ⟨_,none,(request_one k hg).high,rfl,?_⟩
  intro A B ha hb; cases hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  have hd := unit_req hg hI
  obtain ⟨J,rfl,_,_,_,hj⟩ := hI.one_view hg
  have hp := transfer_simple k.tag k.one (unitBank k v J) (coneBank v G)
    (unitBank .H v G.dual) hg.1 hj
  refine Result.mk (.done hg.1.good.next) (Job.gives.high (Job.gives.C hg).next)
    .null (low_H hg) hp ?_
  intro τ hn
  have h4 := hd.2.2 τ hn; have := hn v; have := fee_nn G hn; have := m.cost_nn hn
  simp only [Cell.reserve,unitOffer,coneOffer,simple,unitBank,coneBank,fee_dual,
    ↓reduceIte,mint,ib_zero] at h4 ⊢
  unfold fee at *; grind

theorem choose_small (hi : Fair c i) (hg : Cone c o i G)
    {a b : Stamp} {J K : Guard S}
    (h1 : a = .H → ∀ x, J.bit c o x ≤ seed i c o x) (h2 : a ≠ .H → J=G)
    (h3 : b = .H → ∀ x, K.bit c o x ≤ seed i c o x) (h4 : b ≠ .H → K=G) :
    ∃ W : Obs S, Good c o W ∧
       (∀ x, (J.bit c o x && K.bit c o x) ≤ W x) ∧ (∀ x, W x ≤ G.bit c o x) ∧
       Exact W (i::G.t.touch) (Estimates.smaller a.tag b.tag) := by
  have e (k : Stamp) : k.tag = .H ↔ k = .H := by cases k <;> decide +kernel
  by_cases hit : a=.H ∨ b=.H
  · refine ⟨seed i c o,hi.good o,?_,hg.2,?_⟩
    · intro x; rcases hit with ha|hb
      · exact bool_le_chain (from_and_left _ _) (h1 ha x)
      · exact bool_le_chain (from_and_right _ _) (h3 hb x)
    · simp only [Estimates.smaller,e,hit,↓reduceIte]
      exact Exact.app_left (hi o).alpha G.t.touch
  · have ha : a ≠ .H := fun e => hit (.inl e)
    have hb : b ≠ .H := fun e => hit (.inr e)
    rw [h2 ha,h4 hb]
    refine ⟨G.bit c o,hg.1.good,fun _ => from_and_left _ _,fun _ => Bool.le_refl _,?_⟩
    simp only [Estimates.smaller,e,hit,↓reduceIte]
    exact Exact.app_right hg.1.exact [i]

theorem together (hi : Fair c i) (m : Stock S) (v : Fin S) (o : Bool) (a b : Stamp) :
    Move c o (mint m v false) (.due false (.one a i)) (.due false (.one b i))
      .done (.due false (.C i)) .null .null := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hd hq; subst ql qd qf
  obtain ⟨G,rfl,hg⟩ := hu.high.cone
  refine ⟨_,_,(request_one a hg).high,(request_one b hg).high,?_⟩
  intro A B ha hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  obtain ⟨R,rfl,hR⟩ := hb.high
  have hd := unit_req hg hI; have he := unit_req hg hR
  obtain ⟨J,rfl,_,h1,h2,hj⟩ := hI.one_view hg
  obtain ⟨K,rfl,_,h3,h4,hk⟩ := hR.one_view hg
  obtain ⟨W,hw,ha,hb,hm⟩ := choose_small hi hg h1 h2 h3 h4
  have hc : ∀ x, (J.bit c o x || K.bit c o x) ≤ G.bit c o x := fun x e =>
    (Bool.or_eq_true _ _ |>.mp e).elim (hj x) (hk x)
  have hp := shared a.tag b.tag a.one b.one ha hc hb hm
    (unitBank a i J) (unitBank b i K) (coneBank i G)
  refine Result.mk (.done hw.next) (Job.gives.high (Job.gives.C hg).next) .null .null hp ?_
  intro τ hn
  have h5 := hd.2.2 τ hn; have h6 := he.2.2 τ hn
  have := hn i; have := hn v; have := fee_nn G hn; have := m.cost_nn hn
  simp only [Cell.reserve,unitOffer,coneOffer,simple,coneBank,sumListRat,mint,ib_zero] at h5 h6 ⊢
  unfold fee at *; grind

theorem cc (hm : m.Ready c) (hi : Fair c i) (hj : Fair c j) (o : Bool) (v : Fin S) :
    Move c o (mint m v false) (.due false (.C i)) (.due false (.C j))
      .done (.due false .K) .null .null := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hd hq; subst ql qd qf
  have h0 := hu.high; cases qu <;> try contradiction
  obtain ⟨G,J,K,hg,hj,hk,hle,hf⟩ := hm.pair hi hj o
  have h1 : Job.need c o (.C i) (some G) := hg
  have h2 : Job.need c o (.C j) (some J) := hj
  refine ⟨_,_,h1.high,h2.high,?_⟩
  intro A B ha hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  obtain ⟨R,rfl,hR⟩ := hb.high
  cases hI; cases hR
  obtain ⟨W,hw,hp⟩ := CC hm.fresh hg.1 hj.1 hk hle (coneBank i G) (coneBank j J) (fee K)
  refine Result.mk (.done hw) (Job.gives.high (Job.gives.K hk).next) .null .null hp ?_
  intro τ hn
  have h3 := hf τ hn; have := cost_kit hn m; have := hn i; have := hn j; have := hn v
  have := fee_nn G hn; have := fee_nn J hn; have := fee_nn K hn
  simp only [Cell.reserve,topOffer,coneOffer,simple,coneBank,sumListRat,sumListRat_append,mint,ib_zero]
  unfold fee at *; grind

end Moves
end Coordinated
