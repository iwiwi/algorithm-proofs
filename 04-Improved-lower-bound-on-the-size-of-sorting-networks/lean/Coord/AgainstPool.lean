module

public import Coord.Quantile

/-! # Settling a promise against a wire of unknown dependence -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells SplineCore Cell

namespace Plays
variable {S : Nat} {c : Scope S} {o : Bool} {i : Fin S} {μ : Law S}
variable {B J : Obs S} {I : Offer S} {u : Amount S} {a : Rat}

def poolBill (I : Offer S) (B W Z : Obs S) : Amount S := fun x =>
    (I.deg+1)*indBool (Z x)+(I.deg-1)*indBool (W x)-I.deg*indBool (B x)

theorem pool_extend {W Z : Obs S}
    (lower : ∀ x, W x ≤ B x) (upper : ∀ x, B x ≤ Z x)
    (hw : ∀ x, (I.fire x && B x) ≤ W x) (hv : ∀ x, I.fire x ≤ Z x) :
    Extend (.due false I) (.done B) (.done W) (.done Z) null null (poolBill I B W Z) := by
  intro x l z p q hl hz _ _
  change l = W x at hl; change z = Z x at hz; subst l z
  have h1 := lower x
  have h2 := upper x
  have h3 := hw x
  refine ⟨if B x then W x else Z x,B x,?_,rfl,?_⟩
  · change I.fire x ≤ if B x then W x else Z x
    cases hb : B x
    · exact hv x
    · simpa only [hb,Bool.and_true,↓reduceIte] using h3
  · simp only [debt,id_bit,poolBill]
    cases hb : B x
    · have he : W x = false := by cases h : W x; rfl; have ht := h1 h; rw [hb] at ht; contradiction
      simp only [he,↓reduceIte,Bool.false_eq_true,diff_sum,Bool.and_false,Bool.or_false,ib_zero]
      exact ⟨trivial,trivial,by grind⟩
    · have he := h2 hb
      simp only [he,↓reduceIte,diff_sum,Bool.and_true,Bool.or_true,ib_one]
      exact ⟨trivial,trivial,by grind⟩

theorem pool_bounded (I : Offer S) (B W Z : Obs S) : Bounded (poolBill I B W Z) 20 := by
  intro x
  have hr := I.r.deg_bounds
  unfold poolBill Offer.deg
  cases Z x <;> cases W x <;> cases B x <;> simp only [ib_zero,ib_one] <;> grind

def PoolRule (c : Scope S) (o : Bool) (I : Offer S) (B : Obs S) (l : List (Fin S)) : Prop :=
  ∃ W Z, Good c.next o W ∧ Good c.next o Z ∧
    Play (.due false I) (.done B) (.done W) (.done Z) null null l

def wpool (J B : Obs S) (a : Rat) : Amount S :=
  fun x => if B x then (if J x then 1 else a) else 0

def vpool (J B : Obs S) (u : Amount S) : Amount S :=
  fun x => if J x || B x then 1 else u x

theorem E_wpool (μ : Law S) (J B : Obs S) (a : Rat) :
    E μ (wpool J B a) =
      P μ (fun x => J x && B x)+a*(P μ B-P μ (fun x => J x && B x)) := by
  unfold E P; rw [←expProd_sub,←expProd_mul_left,←expProd_add]
  apply expProd_congr; intro x
  cases h1 : J x <;> cases h2 : B x <;> simp [wpool,h1,h2,indBool] <;> grind

theorem E_vpool (μ : Law S) (J B : Obs S) (u : Amount S) :
    E μ (vpool J B u) =
      P μ J+P μ B-P μ (fun x => J x && B x)+E μ (fun x => indBool (!(J x || B x))*u x) := by
  unfold vpool; rw [E_high μ (fun x => J x || B x),P_or]

theorem pool (hi : c.fresh i) (hj : Good c o I.fire) (hb : Good c o B)
    (ha : unit a) (hu : Level c o u) (l : List (Fin S))
    (pay : ∀ {μ : Law S}, IsLaw μ → Uniform μ l →
      let w := E μ (wpool I.fire B a)
      let v := E μ (vpool I.fire B u)
      I.price μ+h (P μ B) ≤ (I.deg+1)*v+(I.deg-1)*w-I.deg*P μ B+h w+h v) :
    PoolRule c o I B (i::l) := by
  let W := wpool I.fire B a
  let Z := vpool I.fire B u
  have hw : Level c o W := ((Level.const c o ha).high hj).low hb
  have hv : Level c o Z := hu.high (hj.or hb)
  refine ⟨draw o i W,draw o i Z,level_draw hi hw,level_draw hi hv,
    poolBill I B (draw o i W) (draw o i Z),?_,pool_bounded _ _ _ _,?_⟩
  · apply pool_extend
    · intro x; apply draw_below
      cases he : B x
      · simp only [W,wpool,he,Bool.false_eq_true,↓reduceIte,ib_zero]; exact Rat.le_refl
      · exact (hw.range x).2
    · intro x; apply draw_above
      cases he : B x
      · exact (hv.range x).1
      · simp only [Z,vpool,he,Bool.or_true,↓reduceIte,ib_one]; exact Rat.le_refl
    · intro x; apply draw_above
      by_cases he : (I.fire x && B x) = true
      · obtain ⟨h1,h2⟩ := Bool.and_eq_true _ _ |>.mp he
        simp only [W,wpool,h1,h2,↓reduceIte,Bool.true_and,ib_one]; exact Rat.le_refl
      · rw [indBool,ite_eq_right he]; exact (hw.range x).1
    · intro x; apply draw_above
      cases he : I.fire x
      · exact (hv.range x).1
      · simp only [Z,vpool,he,Bool.true_or,↓reduceIte,ib_one]; exact Rat.le_refl
  · intro μ hm hh
    obtain ⟨hun,hg⟩ := Uniform.cons.mp hh
    have h0 := pay hm hg; dsimp only at h0
    have h1 := hw.mean hm hun hi
    have h2 := hv.mean hm hun hi
    have h3 := hw.price hm hun hi
    have h4 := hv.price hm hun hi
    have h5 := I.r.deg_bounds
    have h6 := Rat.mul_le_mul_of_nonneg_left h1.1 (show 0 ≤ I.deg-1 by unfold Offer.deg; grind)
    have h7 := Rat.mul_le_mul_of_nonneg_left h2.1 (show 0 ≤ I.deg+1 by unfold Offer.deg; grind)
    have he : E μ (poolBill I B (draw o i W) (draw o i Z)) =
      (I.deg+1)*P μ (draw o i Z)+(I.deg-1)*P μ (draw o i W)-I.deg*P μ B := by
      unfold poolBill; simp only [E,expProd_sub,expProd_add,expProd_mul_left,P]
    simp only [Covers,price,he,ε]
    unfold Offer.deg at *
    unfold grain at h3 h4 h6 h7
    grind

theorem simple_pool (hi : c.fresh i) (hb : Good c o B) {G : Guard S} (j : Simple)
    (hj : G.Fits c o j.bias) (hne : j ≠ .T) (a : Bank S) :
    PoolRule c o (simple j (G.bit c o) a) B (i::G.t.touch) := by
  have h0 : unit j.low ∧ unit j.high := by cases j <;> unfold unit <;> decide +kernel
  apply pool hi hj.good hb h0.2 ((hj.upper_ok hb).times h0.1)
  intro μ hm hun
  have he := hj.mass hm hun
  have hr := Joint.of_good hm hj.good hb
  rw [he] at hr
  simp only [simple,E_wpool,E_vpool,Offer.price,Role.credit,Offer.deg,Role.deg]
  rw [E_scale μ (fun x => !(G.bit c o x || B x)) j.low (G.upper c o B),
    hj.upper_mean hb hm hun,he]
  exact Estimates.simple_pool j hne (P_unit hm _) hr

theorem X_pool (hi : c.fresh i) (hb : Good c o B) {X : Private S} (hx : X.Ready c o) :
    PoolRule c o (conditional X o) B [i,X.i] := by
  apply pool hi hx.good hb (a:=410/1000) (by unfold unit; decide +kernel)
    ((hx.b_level hb).times (p:=520/1000) (by unfold unit; decide +kernel))
  intro μ hm hun
  have hu := Uniform.one.mp hun
  have he := hx.prob hm hu
  have hr := Joint.of_good hm hx.good hb
  rw [he] at hr
  have hp := P_unit hm X.y
  have hd := hx.shift_ok hm hb
  have ha : 45/100 ≤ condBias (P μ X.y) ∧ condBias (P μ X.y) ≤ 58/100 := by
    unfold condBias; unfold unit at hp; grind
  have est := Estimates.X_pool ha.1 ha.2 (P_unit hm _) hr hd.1 hd.2
  simp only [conditional,E_wpool,E_vpool,Offer.price,Role.credit,Offer.deg,Role.deg]
  rw [E_scale μ (fun x => !(X.bit o x || B x)) (520/1000) (X.b o B),hx.b_mean hm hu hb,he]
  dsimp only at est; grind

theorem E_vconst (hm : IsLaw μ) (J B : Obs S) (a : Rat) :
    E μ (vpool J B (fun _ => a)) = P μ J+P μ B-P μ (fun x => J x && B x)+
      a*(1-P μ J-P μ B+P μ (fun x => J x && B x)) := by
  unfold vpool
  rw [E_high_const hm (fun x => J x || B x),P_or]; grind

theorem A_pool (hi : c.fresh i) (hb : Good c o B) (hj : Good c o J) :
    PoolRule c o (unlimited J) B [i] := by
  apply pool hi hj hb (a:=41630/100000) (by unfold unit; decide +kernel)
    (Level.const c o (a:=27496/100000) (by unfold unit; decide +kernel))
  intro μ hm _
  have est := Estimates.unguarded_pool (P_unit hm _) (P_unit hm _) (Joint.of_good hm hj hb)
  dsimp only at est
  simp only [unlimited,E_wpool,E_vconst hm,Offer.price,Role.credit,Offer.deg,Role.deg]
  grind

theorem W_pool (hi : c.fresh i) (hb : Good c o B) (hj : Good c o J)
    {G : Guard S} (hg : G.Fits c o s) (he : ∀ x, G.bit c o x ≤ J x) :
    PoolRule c o (promoted J G) B (i::G.t.touch) := by
  apply pool hi hj hb (a:=12351/100000) (by unfold unit; decide +kernel)
    (Level.const c o (a:=3984/100000) (by unfold unit; decide +kernel))
  intro μ hm hun
  have hs : s ≤ P μ J := hg.mass hm hun ▸ P_le hm he
  have est := Estimates.promoted_pool hs (P_unit hm _).2 (P_unit hm _) (Joint.of_good hm hj hb)
  dsimp only at est
  simp only [promoted,E_wpool,E_vconst hm,Offer.price,Role.credit,Offer.deg,Role.deg,
    Rat.max_def,hs,↓reduceIte]
  grind

end Plays
end Coordinated
