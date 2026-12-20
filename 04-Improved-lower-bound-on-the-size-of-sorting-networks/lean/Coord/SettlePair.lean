module

public import Coord.Promotion

/-! # A high promise consuming an upper endpoint or a simple guard -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells Cell SplineCore

namespace Plays
variable {S : Nat} {c : Scope S} {o : Bool} {i : Fin S} {μ : Law S}
variable {I : Offer S} {l k : List (Fin S)}
variable {G H : Guard S} {Y Z : Obs S} {p : Rat}

theorem settle_pair (ha : ∀ x, I.fire x ≤ Z x) (he : ∀ x, Y x ≤ Z x)
    (a : Bank S) (l : List (Fin S))
    (pay : ∀ {μ : Law S}, IsLaw μ → Uniform μ l →
      I.price μ+2*V ≤ (I.deg+1)*P μ Z-1+h (P μ Y)+h (P μ Z)+Simple.H.price+ε) :
    Play (.due false I) (.pair true) (.done Y) (.done Z) null
      (.due true (simple .H (fun x => !Y x) a)) l := by
  refine ⟨fun x => (I.deg+1)*indBool (Z x)-1,?_,?_,?_⟩
  · intro x w z p q hw hz _ hq
    change w = Y x at hw; change z = Z x at hz; subst w z
    refine ⟨Z x,Y x,ha x,hq,
      by rw [Bool.and_comm,bit_and_zero (he x)],by rw [Bool.or_comm,bit_or_one (he x)],?_⟩
    rw [diff_ge (he x)]
    simp only [debt,id_bit,inv_bit,ib_flip]
    rw [show (simple .H (fun x => !Y x) a).deg = 1 from rfl]
    grind
  · intro x; have := I.r.deg_bounds
    dsimp only; unfold Offer.deg
    cases Z x <;> simp only [ib_zero,ib_one] <;> grind
  · intro μ hm hw
    have := pay hm hw
    have hb : E μ (fun x => (I.deg+1)*indBool (Z x)-1) = (I.deg+1)*P μ Z-1 := by
      simp only [E,P,expProd_sub,expProd_mul_left,expProd_const μ hm]
    simp only [Covers,price,hb]
    rw [show (simple .H (fun x => !Y x) a).price μ = Simple.H.price from rfl]; grind

theorem settle_simple (hi : c.fresh i) (j : Simple) (hj : j.degreeOne = false)
    (hg : G.Fits c o j.bias) (hh : H.Fits c o s) (a b : Bank S) :
    ∃ Z, Good c.next o Z ∧
      Play (.due false (simple j (G.bit c o) a)) (.pair true) (.done (H.bit c o)) (.done Z) null
        (.due true (simple .H (fun x => !H.bit c o x) b)) (i::(G.t.touch++H.t.touch)) := by
  obtain ⟨hm,hp⟩ := Estimates.settle_pair j hj
  have ht : j.t ≤ 1 := by cases j <;> decide +kernel
  obtain ⟨v,hv,he,hle⟩ := Exact.union hg.good hh.good hg.exact hh.exact
    (Reads.guard _ _ _) (Reads.guard _ _ _) hm ht
  have hu : ∀ x, (G.bit c o x || H.bit c o x) ≤ draw o i v x :=
    fun x => draw_above o i (u:=v) (hle x)
  refine ⟨_,level_draw hi hv,?_⟩
  apply settle_pair (fun x => bool_le_chain (to_or_left _ _) (hu x))
    (fun x => bool_le_chain (to_or_right _ _) (hu x))
  intro μ hm hu
  have hd : 0 ≤ j.deg+1 ∧ j.deg+1 ≤ 4 := by have := j.params false; grind
  have h4 := Near.gain (P_unit hm _) (he.range hv) (he.draw hv hi hm hu) hd.1 hd.2
  have h5 := hh.mass hm (Uniform.append.mp (Uniform.cons.mp hu).2).2
  simp only [simple,Offer.deg,Role.deg,Offer.price,Role.credit,h5,ε]
  unfold grain at h4; grind

theorem Raised.gain (h : Raised c o i G Y Z p) (hm : IsLaw μ) (hu : μ i = unifLaw)
    (hl : Uniform μ G.t.touch) (hg : G.Fits c o p) :
    3*(p+(1-p)*P μ Y) + SplineCore.h (p+(1-p)*P μ Y) ≤
      3*P μ Z + SplineCore.h (P μ Z) + 70*grain := by
  have hp : unit (p+(1-p)*P μ Y) := by
    have h1 := P_unit hm Y
    have h2 := Rat.le_of_lt hg.pos
    have h3 := Rat.le_of_lt hg.small
    have h4 := Rat.mul_nonneg (show 0 ≤ 1-p by grind) h1.1
    have h5 := Rat.mul_le_mul_of_nonneg_left h1.2 (show 0 ≤ 1-p by grind)
    unfold unit; grind
  exact Near.gain (P_unit hm _) hp (h.mean hm hu hl) (by decide) (by decide)

theorem W_pair (hh : H.Fits c o s) (hle : ∀ x, H.bit c o x ≤ Y x)
    (hg : G.Fits c o s) (hr : Raised c o i G Y Z s) (a : Bank S) :
    Play (.due false (promoted Y H)) (.pair true) (.done (G.bit c o)) (.done Z) null
      (.due true (simple .H (fun x => !G.bit c o x) a)) (i::(H.t.touch++G.t.touch)) := by
  apply settle_pair hr.old hr.guard
  intro μ hm hu
  obtain ⟨hi,ha⟩ := Uniform.cons.mp hu
  obtain ⟨hb,hc⟩ := Uniform.append.mp ha
  have hs : s ≤ P μ Y := hh.mass hm hb ▸ P_le hm hle
  have h1 := Estimates.W_one hs (P_unit hm _).2
  have h2 := hr.gain hm hi hc hg
  have h3 : 2*V+1 ≤ 2*Simple.H.price := by decide +kernel
  dsimp only at h1
  simp only [promoted,Offer.deg,Role.deg,Offer.price,Role.credit,Rat.max_def,hs,
    ↓reduceIte,hg.mass hm hc,ε]
  unfold grain at h2; grind

theorem W_simple (hh : H.Fits c o s) (hle : ∀ x, H.bit c o x ≤ Y x)
    (hg : G.Fits c o p) (hr : Raised c o i G Y Z p) (j : Simple) (a : Bank S)
    {X : Obs S} (hx : ∀ x, X x ≤ G.bit c o x)
    (hj : (j.degreeOne = true ∧ p = s) ∨ (j = .C ∧ p = 3/5)) :
    Play (.due false (promoted Y H)) (.due false (simple j X a))
      (.done (G.bit c o)) (.done Z) null null (i::(H.t.touch++G.t.touch)) := by
  apply settle_ordered hr.old hx hr.guard
  intro μ hm hu
  obtain ⟨hi,ha⟩ := Uniform.cons.mp hu
  obtain ⟨hb,hc⟩ := Uniform.append.mp ha
  have hs : s ≤ P μ Y := hh.mass hm hb ▸ P_le hm hle
  have h2 := hr.gain hm hi hc hg
  simp only [promoted,simple,Offer.deg,Role.deg,Offer.price,Role.credit,Rat.max_def,hs,
    ↓reduceIte,hg.mass hm hc,ε]
  unfold grain at h2
  rcases hj with ⟨h1,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨hd,hp,_⟩ := Simple.one h1
    have hh' := Estimates.W_one hs (P_unit hm _).2
    dsimp only at hh'; rw [hd]; grind
  · have hh' := Estimates.W_two hs (P_unit hm _).2
    dsimp only at hh'; simp only [Simple.deg]; grind

end Plays
end Coordinated
