module

public import Coord.Quantile

/-! # A lower pair endpoint against a settled wire -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells SplineCore Cell

namespace Plays
variable {S : Nat} {c : Scope S} {o : Bool} {i : Fin S}
variable {Y : Obs S} {G : Guard S} {I : Offer S}

def PairRule (c : Scope S) (o : Bool) (Y : Obs S) (I : Offer S) (l : List (Fin S)) : Prop :=
  ∃ W Z, Good c.next o W ∧ Good c.next o Z ∧
    Play (.pair false) (.done Y) (.done W) (.done Z) (.due false I) null l

theorem pair_pool (hi : c.fresh i)
    (h0 : I.deg = 1) {w v : Amount S} (hw : Level c o w) (hv : Level c o v)
    (h1 : ∀ x, Y x = true → v x = 1 ∧ draw o i w x ≤ I.fire x)
    (h2 : ∀ x, Y x = false → w x = 0 ∧ draw o i v x ≤ I.fire x)
    (l : List (Fin S)) (pay : ∀ {μ : Law S}, IsLaw μ → Uniform μ l →
      2*V+h (P μ Y) ≤ P μ Y-2*E μ w+h (E μ w)+h (E μ v)+I.price μ) :
    PairRule c o Y I (i::l) := by
  refine ⟨_,_,level_draw hi hw,level_draw hi hv,
    fun x => indBool (Y x)-2*indBool (draw o i w x),?_,?_,?_⟩
  · intro x m u p q hm hu hp _
    change m = draw o i w x at hm
    change u = draw o i v x at hu
    change I.fire x ≤ p at hp
    subst m u
    cases he : Y x
    · obtain ⟨ha,hb⟩ := h2 x he
      refine ⟨draw o i v x,false,fun e => hp (hb e),he.symm,?_,?_,?_⟩
      · simp [draw,ha,raw_zero]
      · simp
      · simp only [debt,id_bit,h0,diff_sum,Bool.and_false,Bool.or_false,draw,ha,raw_zero,ib_zero]
        rw [he,ib_zero]; grind
    · obtain ⟨ha,hb⟩ := h1 x he
      refine ⟨draw o i w x,true,fun e => hp (hb e),he.symm,?_,?_,?_⟩
      · simp
      · simp [draw,ha,raw_one]
      · simp only [debt,id_bit,h0,diff_sum,Bool.and_true,Bool.or_true,ib_one]
        rw [he,ib_one]; grind
  · intro x
    have ha := ib_range (Y x); have hb := ib_range (draw o i w x)
    unfold unit at *; grind
  · intro μ hm hun
    obtain ⟨hiu,hl⟩ := Uniform.cons.mp hun
    have hp := pay hm hl
    have h3 := hw.price hm hiu hi
    have h4 := hv.price hm hiu hi
    have h5 := (hw.mean hm hiu hi).2
    have he : E μ (fun x => indBool (Y x)-2*indBool (draw o i w x)) =
        P μ Y-2*P μ (draw o i w) := by
      simp only [E,P,expProd_sub,expProd_mul_left]
    simp only [Covers,price,he,ε]; unfold grain at h3 h4 h5
    grind

theorem pair_X (hi : c.fresh i) (hy : Good c o Y) :
    PairRule c o Y (conditional ⟨i,Y⟩ o) [i] := by
  apply pair_pool hi (by rfl)
    ((Level.const c o (a:=58/100) (by unfold unit; decide +kernel)).low hy)
    ((Level.const c o (a:=267/1000) (by unfold unit; decide +kernel)).high hy)
  · intro x hx
    refine ⟨by simp [hx],?_⟩
    apply draw_le
    simp only [Private.t,hx,↓reduceIte]
    decide +kernel
  · intro x hx
    refine ⟨by simp [hx],?_⟩
    apply draw_le
    simp only [Private.t,hx,Bool.false_eq_true,↓reduceIte]
    decide +kernel
  · intro μ hm _
    have he : E μ (fun x => if Y x then 58/100 else 0) = 58/100*P μ Y := by
      unfold P E
      rw [←expProd_mul_left]; apply expProd_congr
      intro x; cases Y x <;> simp [indBool]
    have hp := Estimates.conditional_pair (P_unit hm Y)
    dsimp only at hp
    simp only [he,E_high_const hm,conditional,Offer.price,Role.credit]
    grind

def lowT (J Y : Obs S) (u : Amount S) : Amount S :=
  fun x => if J x && Y x then 7/10+3/10*u x else 0

def highT (J Y : Obs S) : Amount S :=
  fun x => if Y x then 1 else (if J x then 525/1000 else 0)

theorem E_lowT (μ : Law S) (J Y : Obs S) (u : Amount S) :
    E μ (lowT J Y u) =
    7/10*P μ (fun x => J x && Y x)+3/10*E μ (fun x => indBool (J x && Y x)*u x) := by
  unfold E P
  rw [←expProd_mul_left,←expProd_mul_left,←expProd_add]
  apply expProd_congr; intro x
  unfold lowT; dsimp only; cases J x && Y x <;> simp [indBool] <;> grind

theorem E_highT (μ : Law S) (J Y : Obs S) :
    E μ (highT J Y) = P μ Y+525/1000*(P μ J-P μ (fun x => J x && Y x)) := by
  unfold E P
  rw [←expProd_sub,←expProd_mul_left,←expProd_add]
  apply expProd_congr; intro x
  unfold highT; dsimp only; cases J x <;> cases Y x <;> simp [indBool] <;> grind

theorem pair_T (hi : c.fresh i) (hy : Good c o Y) (hg : G.Fits c o s) (a : Bank S) :
    PairRule c o Y (simple .T (G.bit c o) a) (i::G.t.touch) := by
  have hu := hg.lower_ok hy
  have hb : Level c o (fun x => 7/10+3/10*G.lower c o Y x) := by
    refine ⟨fun x y he => by rw [hu.visible _ _ he],?_,?_⟩
    · intro x y he; have := hu.rising x y he; grind
    · intro x; have := hu.range x; unfold unit at *; grind
  have hw : Level c o (lowT (G.bit c o) Y (G.lower c o Y)) := hb.low (hg.good.and hy)
  have hv : Level c o (highT (G.bit c o) Y) :=
    ((Level.const c o (a:=525/1000) (by unfold unit; decide +kernel)).low hg.good).high hy
  apply pair_pool hi (by rfl) hw hv
  · intro x hx
    refine ⟨by simp [highT,hx],?_⟩
    apply draw_below
    change _ ≤ indBool (G.bit c o x)
    cases hj : G.bit c o x
    · simp only [lowT,hj,Bool.false_and,Bool.false_eq_true,↓reduceIte,ib_zero]; exact Rat.le_refl
    · exact (hw.range x).2
  · intro x hx
    refine ⟨by simp [lowT,hx],?_⟩
    apply draw_below
    change _ ≤ indBool (G.bit c o x)
    cases hj : G.bit c o x
    · simp only [highT,hj,hx,Bool.false_eq_true,↓reduceIte,ib_zero]; exact Rat.le_refl
    · exact (hv.range x).2
  · intro μ hm hun
    have hr := Joint.of_good hm hg.good hy
    rw [hg.mass hm hun] at hr
    have hp := Estimates.shared_pair (P_unit hm _) hr
    dsimp only at hp
    simp only [E_lowT,E_highT,hg.lower_mean hy hm hun,hg.mass hm hun,simple,Offer.price,Role.credit]
    grind

end Plays
end Coordinated
