module

public import Coord.Interpolate

/-! # Realizing ordered outputs and retaining the larger promise -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells Cell SplineCore

theorem bool_le_chain {a b c : Bool} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  fun h => hbc (hab h)

theorem to_or_left (a b : Bool) : a ≤ (a || b) := by cases a <;> cases b <;> decide
theorem to_or_right (a b : Bool) : b ≤ (a || b) := by cases a <;> cases b <;> decide
theorem from_and_left (a b : Bool) : (a && b) ≤ a := by cases a <;> cases b <;> decide
theorem from_and_right (a b : Bool) : (a && b) ≤ b := by cases a <;> cases b <;> decide

theorem feasible (a b w z : Bool) (hw : (a && b) ≤ w) (hz : (a || b) ≤ z) (he : w ≤ z) :
    ∃ u v, a ≤ u ∧ b ≤ v ∧ w = (u && v) ∧ z = (u || v) := by
  revert hw hz he; cases a <;> cases b <;> cases w <;> cases z <;> decide +kernel

namespace Plays
variable {S : Nat} {c : Scope S} {o : Bool} {i : Fin S} {μ : Law S}
variable {I J K : Offer S} {l k : List (Fin S)} {W Z : Obs S}

theorem retain (hd : I.deg = J.deg) (hk : K.deg = I.deg+1)
    (ha : ∀ x, (I.fire x && J.fire x) ≤ W x) (hb : ∀ x, (I.fire x || J.fire x) ≤ K.fire x)
    (he : ∀ x, W x ≤ K.fire x) (l : List (Fin S))
    (pay : ∀ {μ : Law S}, IsLaw μ → Uniform μ l →
       I.price μ+J.price μ ≤ (I.deg-1)*P μ W+h (P μ W)+K.price μ+ε) :
    Play (.due false I) (.due false J) (.done W) (.due false K) null null l := by
  refine ⟨fun x => (I.deg-1)*indBool (W x),?_,?_,?_⟩
  · intro x w z p q hw hz _ _
    change w = W x at hw; subst w
    change K.fire x ≤ z at hz
    obtain ⟨a,b,h1,h2,h3,h4⟩ := feasible _ _ _ _ (ha x) (bool_le_chain (hb x) hz)
      (bool_le_chain (he x) hz)
    refine ⟨a,b,h1,h2,h3,h4,?_⟩
    have hh := and_or_sum a b
    rw [←h3,←h4] at hh
    rw [diff_sum,←h3,←h4]
    simp only [debt,id_bit,←hd,hk]
    have hm := congrArg (I.deg * ·) hh
    grind
  · intro x; have := I.r.deg_bounds
    dsimp only; unfold Offer.deg
    cases W x <;> simp only [ib_zero,ib_one] <;> grind
  · intro μ hm hl
    have hb := pay hm hl
    have he' : E μ (fun x => (I.deg-1)*indBool (W x)) = (I.deg-1)*P μ W := expProd_mul_left ..
    simp only [Covers,price,he']; grind

theorem settle_equal (hd : I.deg = J.deg)
    (ha : ∀ x, (I.fire x && J.fire x) ≤ W x) (hb : ∀ x, (I.fire x || J.fire x) ≤ Z x)
    (he : ∀ x, W x ≤ Z x) (l : List (Fin S))
    (pay : ∀ {μ : Law S}, IsLaw μ → Uniform μ l →
       I.price μ+J.price μ ≤ (I.deg+1)*P μ Z+(I.deg-1)*P μ W+h (P μ W)+h (P μ Z)+ε) :
    Play (.due false I) (.due false J) (.done W) (.done Z) null null l := by
  refine ⟨fun x => (I.deg+1)*indBool (Z x)+(I.deg-1)*indBool (W x),?_,?_,?_⟩
  · intro x w z p q hw hz _ _
    change w = W x at hw; change z = Z x at hz; subst w z
    obtain ⟨a,b,h1,h2,h3,h4⟩ := feasible _ _ _ _ (ha x) (hb x) (he x)
    refine ⟨a,b,h1,h2,h3,h4,?_⟩
    have hh := and_or_sum a b
    rw [←h3,←h4] at hh
    rw [diff_sum,←h3,←h4]
    simp only [debt,id_bit,←hd]
    have hm := congrArg (I.deg * ·) hh
    grind
  · intro x; have := I.r.deg_bounds
    dsimp only; unfold Offer.deg
    cases W x <;> cases Z x <;> simp only [ib_zero,ib_one] <;> grind
  · intro μ hm hl
    have hb := pay hm hl
    have he' : E μ (fun x => (I.deg+1)*indBool (Z x)+(I.deg-1)*indBool (W x)) =
        (I.deg+1)*P μ Z+(I.deg-1)*P μ W := by simp only [E,P,expProd_add,expProd_mul_left]
    simp only [Covers,price,he']; grind

theorem settle_ordered (ha : ∀ x, I.fire x ≤ Z x) (hb : ∀ x, J.fire x ≤ W x)
    (he : ∀ x, W x ≤ Z x) (l : List (Fin S))
    (pay : ∀ {μ : Law S}, IsLaw μ → Uniform μ l →
       I.price μ+J.price μ ≤ (I.deg+1)*P μ Z+(J.deg-1)*P μ W+h (P μ W)+h (P μ Z)+ε) :
    Play (.due false I) (.due false J) (.done W) (.done Z) null null l := by
  refine ⟨fun x => (I.deg+1)*indBool (Z x)+(J.deg-1)*indBool (W x),?_,?_,?_⟩
  · intro x w z p q hw hz _ _
    change w = W x at hw; change z = Z x at hz; subst w z
    refine ⟨Z x,W x,ha x,hb x,by rw [Bool.and_comm,bit_and_zero (he x)],
      by rw [Bool.or_comm,bit_or_one (he x)],?_⟩
    rw [diff_ge (he x)]
    simp only [debt,id_bit]; grind
  · intro x; have := I.r.deg_bounds; have := J.r.deg_bounds
    dsimp only; unfold Offer.deg
    cases W x <;> cases Z x <;> simp only [ib_zero,ib_one] <;> grind
  · intro μ hm hl
    have hb := pay hm hl
    have he' : E μ (fun x => (I.deg+1)*indBool (Z x)+(J.deg-1)*indBool (W x)) =
        (I.deg+1)*P μ Z+(J.deg-1)*P μ W := by simp only [E,P,expProd_add,expProd_mul_left]
    simp only [Covers,price,he']; grind

end Plays
end Coordinated
