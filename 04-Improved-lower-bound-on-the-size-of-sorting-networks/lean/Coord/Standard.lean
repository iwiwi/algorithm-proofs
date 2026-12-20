module

public import Coord.Default

/-! # Regular contacts with a fresh input, pair, pool or another promise -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

namespace Moves
open Plays

variable {S : Nat} {c : Scope S} {o : Bool} {m : Stock S} {v : Fin S}
variable {j k : Job S}

theorem high_free (hm : m.Ready c) (hf : j.Fair c) (hn : j.normal = true) (o : Bool) (v : Fin S) :
    Move c o (mint m v false) (.due false j) .free .done .done .null .null := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hu hd hq; subst ql qu qd qf
  refine ⟨_,none,(hf.call hm o).high,rfl,?_⟩
  intro A B ha hb; cases hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  obtain ⟨_,_,h1,h2⟩ := hI.ordinary hm hf hn
  obtain ⟨W,Z,h3,h4,hp⟩ := soloF hm.fresh h1
  refine Result.mk (.done h3) (.done h4) .null .null hp ?_
  intro τ ht; have := h2.pay v τ ht
  simp only [Cell.reserve]; grind

theorem high_lower (hm : m.Ready c) (hf : j.Fair c) (hn : j.normal = true) (o : Bool) (v : Fin S) :
    Move c o (mint m v false) (.due false j) (.pair false) .done .done .null .done := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hu hd hq; subst ql qu qd qf
  refine ⟨_,none,(hf.call hm o).high,rfl,?_⟩
  intro A B ha hb; cases hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  obtain ⟨_,_,h1,h2⟩ := hI.ordinary hm hf hn
  obtain ⟨W,Z,U,h3,h4,h5,hp⟩ := soloP hm.fresh h1
  refine Result.mk (.done h3) (.done h4) .null (.done h5) hp ?_
  intro τ ht; have := h2.pay v τ ht
  simp only [Cell.reserve]; grind

theorem high_pool (hm : m.Ready c) (hf : j.Fair c) (hn : j.normal = true) (o : Bool) (v : Fin S) :
    Move c o (mint m v false) (.due false j) .done .done .done .null .null := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hu hd hq; subst ql qu qd qf
  obtain ⟨q,h1,h2⟩ := Job.pool hm hf hn o v
  refine ⟨q,none,h1.high,rfl,?_⟩
  intro A B ha hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  cases hb with
  | done hy =>
    obtain ⟨_,⟨W,Z,h3,h4,hp⟩,h5⟩ := h2 hI hy
    refine Result.mk (.done h3) (.done h4) .null .null hp ?_
    intro τ ht; have := h5 τ ht
    simp only [Cell.reserve]; grind

theorem opposite (hm : m.Ready c) (hf : j.Fair c) (hg : k.Fair c)
    (hn : j.normal = true) (hk : k.normal = true) (o : Bool) (v : Fin S) :
    Move c o (mint m v false) (.due false j) (.due true k) .done .done .null .null := by
  intro ql qu qd qf hl hu hd hq
  simp only [need] at hl hu hd hq; subst ql qu qd qf
  refine ⟨_,_,(hf.call hm o).high,(hg.call hm (!o)).low,?_⟩
  intro A B ha hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  obtain ⟨J,rfl,hJ⟩ := hb.low
  obtain ⟨_,_,h1,h2⟩ := hI.ordinary hm hf hn
  obtain ⟨_,_,h3,h4⟩ := hJ.ordinary hm hg hk
  obtain ⟨W,Z,h5,h6,hp⟩ := Plays.opposite hm.fresh h1 h3
  exact Result.mk (.done h5) (.done h6) .null .null hp (h2.both h4 v true W Z)

theorem duo (hm : m.Ready c) (hf : j.Fair c) (hg : k.Fair c)
    (hn : j.normal = true) (hk : k.normal = true) (o : Bool) (v : Fin S)
    (d : Duo) (hd : j.role = d.first) (he : k.role = d.second) :
    Move c o (mint m v false) (.due false j) (.due false k) .done .done .null .null := by
  intro ql qu qd qf hl hu hu' hq
  simp only [need] at hl hu hu' hq; subst ql qu qd qf
  refine ⟨_,_,(hf.call hm o).high,(hg.call hm o).high,?_⟩
  intro A B ha hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  obtain ⟨J,rfl,hJ⟩ := hb.high
  obtain ⟨hi,_,h1,h2⟩ := hI.ordinary hm hf hn
  obtain ⟨hj,_,h3,h4⟩ := hJ.ordinary hm hg hk
  obtain ⟨W,Z,h5,h6,hp⟩ := Plays.duo hm.fresh h1 h3 d (hi.trans hd) (hj.trans he)
  exact Result.mk (.done h5) (.done h6) .null .null hp (h2.both h4 v false W Z)

theorem kk (hm : m.Ready c) (o : Bool) (v : Fin S) :
    Move c o (mint m v false) (.due false .K) (.due false .K) .done .done .null .null := by
  intro ql qu qd qf hl hu hu' hq
  simp only [need] at hl hu hu' hq; subst ql qu qd qf
  refine ⟨none,none,by trivial,by trivial,?_⟩
  intro A B ha hb
  obtain ⟨I,rfl,hI⟩ := ha.high
  obtain ⟨J,rfl,hJ⟩ := hb.high
  cases hI with
  | @K G hg =>
    cases hJ with
    | @K H hh =>
      obtain ⟨W,Z,h5,h6,hp⟩ := Plays.KK hm.fresh hg hh (fee G) (fee H)
      refine Result.mk (.done h5) (.done h6) .null .null hp ?_
      intro τ hn
      have := cost_kit hn m; have := hn v
      simp only [Cell.reserve,topOffer,simple,sumListRat,sumListRat_append,fee,mint,ib_zero]
      grind

end Moves
end Coordinated
