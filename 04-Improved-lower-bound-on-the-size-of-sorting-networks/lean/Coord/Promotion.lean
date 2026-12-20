module

public import Coord.AgainstPool
public import Coord.TwoHigh

/-! # Promoting and settling a degree-two guard -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells Cell SplineCore

namespace Plays
variable {S : Nat} {c : Scope S} {o : Bool} {i : Fin S} {μ : Law S}
variable {I J : Offer S} {l k : List (Fin S)}
variable {G H : Guard S} {Y Z : Obs S} {p : Rat}

structure Raised (c : Scope S) (o : Bool) (i : Fin S) (G : Guard S)
    (Y Z : Obs S) (p : Rat) : Prop where
  good : Good c.next o Z
  guard : ∀ x, G.bit c o x ≤ Z x
  old : ∀ x, Y x ≤ Z x
  mean : ∀ {μ : Law S}, IsLaw μ → μ i = unifLaw → Uniform μ G.t.touch →
    Near (P μ Z) (p+(1-p)*P μ Y)

theorem raise_bit (hi : c.fresh i) (hg : G.Fits c o p) (hy : Good c o Y) :
    ∃ Z, Raised c o i G Y Z p := by
  let u := vpool (G.bit c o) Y (fun x => p*G.upper c o Y x)
  have hp : unit p := ⟨Rat.le_of_lt hg.pos,Rat.le_of_lt hg.small⟩
  have hu : Level c o u := ((hg.upper_ok hy).times hp).high (hg.good.or hy)
  have he : ∀ x, (G.bit c o x || Y x) ≤ draw o i u x := by
    intro x hx
    simp only [draw,u,vpool,hx,↓reduceIte,raw_one]
  refine ⟨_,level_draw hi hu,fun x => bool_le_chain (to_or_left _ _) (he x),
    fun x => bool_le_chain (to_or_right _ _) (he x),?_⟩
  intro μ hm hv hw
  have ee : E μ u = p+(1-p)*P μ Y := by
    rw [show u = _ from (rfl : u = vpool (G.bit c o) Y (fun x => p*G.upper c o Y x)),E_vpool,
      E_scale μ (fun x => !(G.bit c o x || Y x)) p (G.upper c o Y),
      hg.upper_mean hy hm hw,hg.mass hm hw]
    have hc := Rat.div_mul_cancel (a:=P μ (fun x => G.bit c o x && Y x)) (Rat.ne_of_gt hg.pos)
    grind
  rw [←ee]
  exact hu.mean hm hv hi

theorem Raised.price (h : Raised c o i G Y Z s) (hm : IsLaw μ) (hu : μ i = unifLaw)
    (hg : Uniform μ G.t.touch) :
    Q (s+g*P μ Y) ≤ Role.W.credit (P μ Z)+2112*grain := by
  have he : Near (P μ Z) (s+g*P μ Y) := by
    have h0 := h.mean hm hu hg
    rw [show (1-s) = g by decide +kernel] at h0; exact h0
  have hp := P_unit hm Y
  have hq : s ≤ s+g*P μ Y ∧ s+g*P μ Y ≤ 1 := by
    unfold g s; unfold unit at hp; grind
  have h1 := he.credit (P_unit hm _) ⟨Rat.le_trans (by decide +kernel : 0 ≤ s) hq.1,hq.2⟩ Role.W
  have hc : Role.W.credit (s+g*P μ Y) = Q (s+g*P μ Y) := by
    simp only [Role.credit,Rat.max_def,hq.1,↓reduceIte]
  rw [hc] at h1; exact h1

theorem transfer (h1 : I.deg = 1) (h2 : J.deg = 2)
    (ha : ∀ x, I.fire x ≤ J.fire x) (hb : ∀ x, Y x ≤ J.fire x)
    (a : Bank S) (l : List (Fin S))
    (pay : ∀ {μ : Law S}, IsLaw μ → Uniform μ l →
      I.price μ+2*V ≤ -1+h (P μ Y)+J.price μ+Simple.H.price+ε) :
    Play (.due false I) (.pair true) (.done Y) (.due false J) null
      (.due true (simple .H (fun x => !Y x) a)) l := by
  refine ⟨fun _ => -1,?_,fun x => by dsimp only; decide +kernel,?_⟩
  · intro x w z p q hw hz _ hq
    change w = Y x at hw; subst w
    have he := bool_le_chain (hb x) (show J.fire x ≤ z from hz)
    refine ⟨z,Y x,bool_le_chain (ha x) hz,hq,
      by rw [Bool.and_comm,bit_and_zero he],by rw [Bool.or_comm,bit_or_one he],?_⟩
    rw [diff_ge he]
    simp only [debt,id_bit,inv_bit,h1,h2,ib_flip]
    rw [show (simple .H (fun x => !Y x) a).deg = 1 from rfl]
    grind
  · intro μ hm hw
    have := pay hm hw
    simp only [Covers,price,E_same hm]
    rw [show (simple .H (fun x => !Y x) a).price μ = Simple.H.price from rfl]; grind

theorem transfer_simple (j : Simple) (hj : j.degreeOne = true) (a b d : Bank S)
    (hg : G.Fits c o s) {X : Obs S} (ha : ∀ x, X x ≤ G.bit c o x) :
    Play (.due false (simple j X a)) (.pair true) (.done (G.bit c o))
      (.due false (simple .C (G.bit c o) b)) null
      (.due true (simple .H (fun x => !G.bit c o x) d)) G.t.touch := by
  refine transfer (I:=simple j X a) (J:=simple .C (G.bit c o) b) (Y:=G.bit c o) (Simple.one hj).1 rfl ha (fun _ => Bool.le_refl _) d _ ?_
  intro μ hm hu
  have := Estimates.transfer j hj
  simp only [simple,Offer.price,Role.credit,hg.mass hm hu,ε]; grind

theorem promote_pair (hg : G.Fits c o s) (h : Raised c o i G Y Z s) (a : Bank S) :
    Play (.due false (unlimited Y)) (.pair true) (.done (G.bit c o)) (.due false (promoted Z G))
      null (.due true (simple .H (fun x => !G.bit c o x) a)) (i::G.t.touch) := by
  refine transfer rfl rfl h.old h.guard a _ ?_
  intro μ hm hu
  obtain ⟨hi,hg'⟩ := Uniform.cons.mp hu
  have hp := h.price hm hi hg'
  have hs := Estimates.create_W_pair (P μ Y)
  rw [hg.mass hm hg']
  change Coordinated.G (P μ Y)+2*V ≤ -1+SplineCore.h s+Role.W.credit (P μ Z)+Simple.H.price+ε
  unfold grain at hp; unfold ε; grind

theorem promote_one (hg : G.Fits c o s) (h : Raised c o i G Y Z s)
    (j : Simple) (hj : j.degreeOne = true) (a : Bank S)
    {X : Obs S} (hx : ∀ x, X x ≤ G.bit c o x) :
    Play (.due false (unlimited Y)) (.due false (simple j X a))
      (.done (G.bit c o)) (.due false (promoted Z G)) null null (i::G.t.touch) := by
  refine retain (I:=unlimited Y) (J:=simple j X a) (K:=promoted Z G)
    (Simple.one hj).1.symm (by change (2:Rat) = 1+1; decide +kernel)
    (fun x => bool_le_chain (from_and_right _ _) (hx x)) ?_ h.guard _ ?_
  · intro x hh
    exact (Bool.or_eq_true _ _ |>.mp hh).elim (h.old x) (bool_le_chain (hx x) (h.guard x))
  · intro μ hm hu
    obtain ⟨hi,hg'⟩ := Uniform.cons.mp hu
    have hp := h.price hm hi hg'
    have hs := Estimates.create_W (P μ Y)
    have hj' := (Simple.one hj).2.1
    rw [hg.mass hm hg']
    change Coordinated.G (P μ Y)+j.price ≤ ((1:Rat)-1)*s+_+Role.W.credit (P μ Z)+ε
    unfold grain at hp; unfold ε; grind

end Plays
end Coordinated
