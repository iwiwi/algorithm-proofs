module

public import Coord.Quantile

/-! # A high promise and an input of the other polarity -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells SplineCore Cell

namespace Plays
variable {S : Nat} {c : Scope S} {o : Bool} {i : Fin S} {μ : Law S}
variable {I J : Offer S} {l k : List (Fin S)} {f : Bool}

structure Available (c : Scope S) (o : Bool) (I : Offer S) (l : List (Fin S)) : Prop where
  good : Good c o I.fire
  ordinary : I.r ≠ .X
  dist : ∀ {μ : Law S}, IsLaw μ → Uniform μ l →
    P μ I.fire = I.r.prob (P μ I.proxy) ∧ (I.r = .W → s ≤ P μ I.proxy)

theorem available_simple {G : Guard S} {j : Simple}
    (hg : G.Fits c o j.bias) (a : Bank S) :
    Available c o (simple j (G.bit c o) a) G.t.touch :=
  ⟨hg.good,by simp [simple],fun hm hl => ⟨hg.mass hm hl,by simp [simple]⟩⟩

theorem available_A {Y : Obs S} (hy : Good c o Y) : Available c o (unlimited Y) [] :=
  ⟨hy,by simp [unlimited],fun _ _ => ⟨rfl,by simp [unlimited]⟩⟩

theorem available_W {Y : Obs S} {G : Guard S} (hy : Good c o Y) (hg : G.Fits c o s)
    (hle : ∀ x, G.bit c o x ≤ Y x) : Available c o (promoted Y G) G.t.touch :=
  ⟨hy,by simp [promoted],fun hm hw => ⟨rfl,fun _ => hg.mass hm hw ▸ P_le hm hle⟩⟩

def solo (I : Offer S) (f : Bool) : Amount S :=
  fun x => if I.fire x then 1 else I.r.aug f

theorem Available.level (ha : Available c o I l) (f : Bool) :
    Level c o (solo I f) := by
  have hr := I.r.range_aug f
  exact (Level.const c o (a:=I.r.aug f) (by unfold unit; grind)).high ha.good

theorem solo_le (I : Offer S) (f : Bool) (x : World S) :
    indBool (I.fire x) ≤ solo I f x ∧ 3/8 ≤ solo I f x ∧ (f = false → 1/2 ≤ solo I f x) := by
  have := I.r.range_aug f
  unfold solo; cases I.fire x <;> simp [indBool] <;> grind

theorem Available.mean (ha : Available c o I l) (f : Bool) (hm : IsLaw μ) (hl : Uniform μ l) :
    E μ (solo I f) = I.r.assigned f (P μ I.proxy) := by
  unfold solo; rw [E_high_const hm,(ha.dist hm hl).1]; rfl

theorem Available.solo_price (ha : Available c o I l) (f : Bool) (hm : IsLaw μ)
    (hl : Uniform μ l) {p : Rat} (hp : unit p) (hne : Near p (E μ (solo I f))) :
    I.price μ + (if f then 593/1000 else 51/100) ≤ (I.deg+1)*p + h p + 100*grain := by
  have h1 := Estimates.solo I.r f (P_unit hm I.proxy) ha.ordinary (ha.dist hm hl).2
  rw [←ha.mean f hm hl] at h1
  have h2 := hne.price hp (E_unit hm (ha.level f).range)
  have h3 := I.r.deg_bounds
  have h4 := Rat.mul_le_mul_of_nonneg_left hne.1 (show 0 ≤ I.r.deg+1 by grind)
  unfold Offer.price Offer.deg; unfold grain at h2 h4 ⊢; grind

theorem soloF (hi : c.fresh i) (ha : Available c o I l) :
    ∃ W Z, Good c.next o W ∧ Good c.next o Z ∧
      Play (.due false I) free (.done W) (.done Z) null null (i::l) := by
  let W := coin o i (3/8)
  let Z := draw o i (solo I true)
  have h0 : unit (3/8) := by unfold unit; decide +kernel
  have hw : Good c.next o W := coin_good hi o h0
  have hv : Good c.next o Z := level_draw hi (ha.level true)
  refine ⟨W,Z,hw,hv,fun x => (I.deg+1)*indBool (Z x)-indBool (W x),?_,?_,?_⟩
  · intro x w z p q hh hz _ _
    change w = W x at hh; change z = Z x at hz; subst w z
    obtain ⟨h1,h2,_⟩ := solo_le I true x
    have hx : W x ≤ Z x := draw_le o i (u:=fun _ => 3/8) (v:=solo I true) h2
    refine ⟨Z x,W x,draw_above o i (u:=solo I true) h1,trivial,
      by rw [Bool.and_comm,bit_and_zero hx],by rw [Bool.or_comm,bit_or_one hx],?_⟩
    rw [diff_ge hx]
    simp only [debt,id_bit]; grind
  · intro x
    have := I.r.deg_bounds; dsimp only; unfold Offer.deg
    cases Z x <;> cases W x <;> simp only [ib_zero,ib_one] <;> grind
  · intro μ hm hl
    obtain ⟨hun,hl⟩ := Uniform.cons.mp hl
    have hp := ha.solo_price true hm hl (P_unit hm _) ((ha.level true).mean hm hun hi)
    have hc : P μ W = 3/8 := coin_prob hm hun hi o h0 (by unfold exactGrid; decide +kernel)
    have he : E μ (fun x => (I.deg+1)*indBool (Z x)-indBool (W x)) =
        (I.deg+1)*P μ Z-P μ W := by simp only [E,P,expProd_sub,expProd_mul_left]
    have hs := Estimates.soloF
    simp only [Covers,price,he,hc,ε]; simp only [↓reduceIte,grain] at hp; grind

theorem soloP (hi : c.fresh i) (ha : Available c o I l) :
    ∃ W Z U, Good c.next o W ∧ Good c.next o Z ∧ Good c.next o U ∧
      Play (.due false I) (.pair false) (.done W) (.done Z) null (.done U) (i::l) := by
  let W := coin o i (1/4)
  let U := coin o i (5/8)
  let Z := draw o i (solo I false)
  have h0 : unit (1/4) := by unfold unit; decide +kernel
  have h5 : unit (5/8) := by unfold unit; decide +kernel
  refine ⟨W,Z,U,coin_good hi o h0,level_draw hi (ha.level false),coin_good hi o h5,
    fun x => (I.deg+1)*indBool (Z x)+indBool (U x)-2*indBool (W x),?_,?_,?_⟩
  · intro x w z p q hh hz _ hq
    change w = W x at hh; change z = Z x at hz; change q = U x at hq; subst w z q
    obtain ⟨h1,h2,_⟩ := solo_le I false x
    have hx : W x ≤ Z x :=
      draw_le o i (u:=fun _ => 1/4) (v:=solo I false) (x:=x) (by grind)
    have hy : W x ≤ U x := coin_le o i x (by decide +kernel : (1/4:Rat) ≤ 5/8)
    refine ⟨Z x,W x,draw_above o i (u:=solo I false) h1,hy,
      by rw [Bool.and_comm,bit_and_zero hx],by rw [Bool.or_comm,bit_or_one hx],?_⟩
    rw [diff_ge hx]
    simp only [debt,id_bit]; grind
  · intro x
    have := I.r.deg_bounds; dsimp only; unfold Offer.deg
    have ha := ib_range (W x); have hb := ib_range (U x)
    unfold unit at ha hb
    cases Z x <;> simp only [ib_zero,ib_one] <;> grind
  · intro μ hm hl
    obtain ⟨hun,hl⟩ := Uniform.cons.mp hl
    have hp := ha.solo_price false hm hl (P_unit hm _) ((ha.level false).mean hm hun hi)
    have hc : P μ W = 1/4 := coin_prob hm hun hi o h0 (by unfold exactGrid; decide +kernel)
    have hd : P μ U = 5/8 := coin_prob hm hun hi o h5 (by unfold exactGrid; decide +kernel)
    have he : E μ (fun x => (I.deg+1)*indBool (Z x)+indBool (U x)-2*indBool (W x)) =
        (I.deg+1)*P μ Z+P μ U-2*P μ W := by simp only [E,P,expProd_sub,expProd_add,expProd_mul_left]
    have hs := Estimates.soloP
    simp only [Covers,price,he,hc,hd,ε]; simp only [Bool.false_eq_true,↓reduceIte,grain] at hp; grind

end Plays
end Coordinated
