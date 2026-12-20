module

public import Coord.Solo

/-! # Opposite polarities and opposite endpoints -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells SplineCore Cell

namespace Plays
variable {S : Nat} {c : Scope S} {o : Bool} {i : Fin S} {μ : Law S}
variable {I J : Offer S} {l k : List (Fin S)}

theorem Near.neg {p q : Rat} (hn : Near p (1-q)) : Near (1-p) q := by
  unfold Near at *; grind

theorem opposite (hi : c.fresh i) (ha : Available c o I l) (hb : Available c (!o) J k) :
    ∃ W Z, Good c.next o W ∧ Good c.next o Z ∧
      Play (.due false I) (.due true J) (.done W) (.done Z) null null (i::(l++k)) := by
  let u := fun x => 1-solo J false x
  let W := draw o i u
  let Z := draw o i (solo I false)
  have hu : Level c o u := by
    have h := (hb.level false).neg
    rw [Bool.not_not] at h; exact h
  refine ⟨W,Z,level_draw hi hu,level_draw hi (ha.level false),
    fun x => (I.deg+1)*indBool (Z x)+(J.deg+1)*(1-indBool (W x))-1,?_,?_,?_⟩
  · intro x w z p q hw hz _ _
    change w = W x at hw; change z = Z x at hz; subst w z
    have h1 := solo_le I false x
    have h2 := solo_le J false x
    have hx : W x ≤ Z x :=
      draw_le o i (u:=u) (v:=solo I false) (x:=x) (by unfold u; grind)
    have hy : W x ≤ !(J.fire x) := draw_below o i (u:=u) (x:=x)
      (by unfold u; rw [ib_flip]; grind)
    have hl : J.fire x ≤ !(W x) := by
      intro he; rw [he] at hy
      cases hw : W x
      · rfl
      · exact hy hw
    refine ⟨Z x,W x,draw_above o i (u:=solo I false) h1.1,hl,
      by rw [Bool.and_comm,bit_and_zero hx],by rw [Bool.or_comm,bit_or_one hx],?_⟩
    rw [diff_ge hx]; simp only [debt,id_bit,inv_bit,ib_flip]; grind
  · intro x
    have := I.r.deg_bounds; have := J.r.deg_bounds
    dsimp only; unfold Offer.deg
    cases Z x <;> cases W x <;> simp only [ib_zero,ib_one] <;> grind
  · intro μ hm hl
    obtain ⟨hun,hg⟩ := Uniform.cons.mp hl
    obtain ⟨hl,hk⟩ := Uniform.append.mp hg
    have h1 := ha.solo_price false hm hl (P_unit hm _) ((ha.level false).mean hm hun hi)
    have h2 : E μ u = 1-E μ (solo J false) := by simp only [u,E,expProd_sub,expProd_const μ hm]
    have h3 : Near (P μ W) (E μ u) := hu.mean hm hun hi
    rw [h2] at h3
    have hw := P_unit hm W
    have h4 := hb.solo_price false hm hk (by unfold unit at *; grind) (Near.neg h3)
    rw [h_symm hw.1 hw.2] at h4
    have he : E μ (fun x => (I.deg+1)*indBool (Z x)+(J.deg+1)*(1-indBool (W x))-1) =
        (I.deg+1)*P μ Z+(J.deg+1)*(1-P μ W)-1 := by
      simp only [E,P,expProd_sub,expProd_mul_left,expProd_add,expProd_const μ hm]
    simp only [Covers,price,he,ε]
    simp only [Bool.false_eq_true,↓reduceIte,grain] at h1 h4; grind

theorem pairOpp (hi : c.fresh i) (o : Bool) :
    ∃ W Z U L, Good c.next o W ∧ Good c.next o Z ∧ Good c.next o U ∧ Good c.next o L ∧
      Play (.pair false) (.pair true) (.done W) (.done Z) (.done U) (.done L) [i] := by
  let W := coin o i (1/4)
  let Z := coin o i (3/4)
  let L := coin o i (3/8)
  let U := coin o i (5/8)
  have h1 : unit (1/4) := by unfold unit; decide +kernel
  have h2 : unit (3/4) := by unfold unit; decide +kernel
  have h3 : unit (3/8) := by unfold unit; decide +kernel
  have h4 : unit (5/8) := by unfold unit; decide +kernel
  refine ⟨W,Z,U,L,coin_good hi o h1,coin_good hi o h2,coin_good hi o h4,coin_good hi o h3,
    fun x => 2*indBool (Z x)-2*indBool (W x)+indBool (U x)-indBool (L x),?_,?_,?_⟩
  · intro x w z p q hw hz hp hq
    change w = W x at hw; change z = Z x at hz
    change p = U x at hp; change q = L x at hq; subst w z p q
    have ha : W x ≤ Z x := coin_le o i x (by decide +kernel : (1/4:Rat) ≤ 3/4)
    have hb : W x ≤ U x := coin_le o i x (by decide +kernel : (1/4:Rat) ≤ 5/8)
    have hc : L x ≤ Z x := coin_le o i x (by decide +kernel : (3/8:Rat) ≤ 3/4)
    have hd : (!Z x) ≤ !(L x) := by
      cases hL : L x <;> cases hZ : Z x <;> simp only [hL,hZ] at hc <;> revert hc <;> decide
    refine ⟨W x,Z x,hb,hd,(bit_and_zero ha).symm,(bit_or_one ha).symm,?_⟩
    rw [diff_le ha]; simp only [debt,id_bit,inv_bit,ib_flip]; grind
  · intro x
    have ha := ib_range (W x); have hb := ib_range (U x)
    have hc := ib_range (Z x); have hd := ib_range (L x)
    unfold unit at *; grind
  · intro μ hm hu
    have hun := Uniform.one.mp hu
    have ha : P μ W = 1/4 := coin_prob hm hun hi o h1 (by unfold exactGrid; decide +kernel)
    have hb : P μ Z = 3/4 := coin_prob hm hun hi o h2 (by unfold exactGrid; decide +kernel)
    have hc : P μ L = 3/8 := coin_prob hm hun hi o h3 (by unfold exactGrid; decide +kernel)
    have hd : P μ U = 5/8 := coin_prob hm hun hi o h4 (by unfold exactGrid; decide +kernel)
    have he : E μ (fun x => 2*indBool (Z x)-2*indBool (W x)+indBool (U x)-indBool (L x)) =
        2*P μ Z-2*P μ W+P μ U-P μ L := by
      simp only [E,P,expProd_sub,expProd_add,expProd_mul_left]
    have hs := Estimates.PPopp
    have hc1 : h (3/4) = h (1/4) := by decide +kernel
    have hc2 : h (5/8) = h (3/8) := by decide +kernel
    simp only [Covers,price,he,ha,hb,hc,hd,hc1,hc2,ε]
    grind

end Plays
end Coordinated
