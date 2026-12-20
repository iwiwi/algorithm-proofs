module

public import Coord.Solo
public import Coord.JointDraw

/-! # Exact payment with unequal degrees -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells Cell SplineCore

namespace Plays
variable {S : Nat} {c : Scope S} {o : Bool} {i : Fin S} {μ : Law S}
variable {I J : Offer S} {l k : List (Fin S)}

theorem Available.cost (ha : Available c o I l) (hm : IsLaw μ) (hl : Uniform μ l) :
    I.price μ = I.r.credit (P μ I.fire) ∧
    (I.r = .W → s ≤ P μ I.fire) ∧
    (I.r = .simple .C → P μ I.fire = s) ∧
    (I.r = .simple .K → P μ I.fire = 3/4) := by
  have he := ha.dist hm hl
  have hx := ha.ordinary
  unfold Offer.price
  cases e : I.r with
  | simple j =>
    rw [e] at he; cases j <;> simp [Role.credit,he.1,Role.prob,Simple.bias]
  | A | W => rw [e] at he; simp only [he.1,Role.prob]; grind
  | X => exact (hx e).elim

def twoBill (I J : Offer S) (W Z R : Obs S) : Amount S := fun x =>
  (I.deg+1)*indBool (Z x)+(I.deg-1)*indBool (W x)+(J.deg-I.deg)*indBool (R x)

theorem twoBound (I J : Offer S) (W Z R : Obs S) : Bounded (twoBill I J W Z R) 20 := by
  intro x; have := I.r.deg_bounds; have := J.r.deg_bounds
  unfold twoBill Offer.deg
  cases Z x <;> cases W x <;> cases R x <;> simp only [ib_zero,ib_one] <;> grind

theorem twoExt {W Z R : Obs S}
    (he : ∀ x, ∃ a, I.fire x ≤ a ∧ J.fire x ≤ R x ∧
      W x = (a && R x) ∧ Z x = (a || R x)) :
    Extend (.due false I) (.due false J) (.done W) (.done Z) null null (twoBill I J W Z R) := by
  intro x w z p q hw hz _ _
  change w = W x at hw; change z = Z x at hz; subst w z
  obtain ⟨a,h1,h2,h3,h4⟩ := he x
  refine ⟨a,R x,h1,h2,h3,h4,?_⟩
  have hh := and_or_sum a (R x)
  rw [←h3,←h4] at hh
  rw [diff_sum,←h3,←h4]
  have hm := congrArg (I.deg * ·) hh
  simp only [debt,id_bit,twoBill]; grind

theorem duo (hi : c.fresh i) (ha : Available c o I l) (hb : Available c o J k)
    (j : Duo) (hI : I.r = j.first) (hJ : J.r = j.second) :
    ∃ W Z, Good c.next o W ∧ Good c.next o Z ∧
      Play (.due false I) (.due false J) (.done W) (.done Z) null null (i::(l++k)) := by
  let W := Duo.out o i I.fire J.fire j.low
  let Z := Duo.out o i I.fire J.fire j.high
  let R := Duo.out o i I.fire J.fire j.other
  have hw : Good c.next o W := Duo.good_out ha.good hb.good hi
    (fun a b => (j.row_ranges a b).1) (fun a b d e x y => (j.row_monotone a b d e x y).1)
  have hz : Good c.next o Z := Duo.good_out ha.good hb.good hi
    (fun a b => (j.row_ranges a b).2.1) (fun a b d e x y => (j.row_monotone a b d e x y).2)
  refine ⟨W,Z,hw,hz,twoBill I J W Z R,twoExt (fun x => ⟨_,j.ordered o i I.fire J.fire x⟩),
    twoBound _ _ _ _ _,?_⟩
  intro μ hm hun
  obtain ⟨hu,hl⟩ := Uniform.cons.mp hun
  obtain ⟨hl,hk⟩ := Uniform.append.mp hl
  obtain ⟨h₁,h₂,_⟩ := ha.cost hm hl
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hb.cost hm hk
  rw [hI] at h₁ h₂
  rw [hJ] at h₃ h₄ h₅ h₆
  have hp := j.paid (P_unit hm I.fire) (P_unit hm J.fire) h₂ h₄ h₅ h₆
    (Joint.of_good hm ha.good hb.good)
  have he := j.means (P μ I.fire) (P μ J.fire) (P μ (fun x => I.fire x && J.fire x))
  have hW := Duo.expected ha.good hb.good hi hm hu (f:=j.low)
    (fun a b => (j.row_ranges a b).1) (fun a b => (j.row_ranges a b).2.2.2.1)
  have hZ := Duo.expected ha.good hb.good hi hm hu (f:=j.high)
    (fun a b => (j.row_ranges a b).2.1) (fun a b => (j.row_ranges a b).2.2.2.2.1)
  have hR := Duo.expected ha.good hb.good hi hm hu (f:=j.other)
    (fun a b => (j.row_ranges a b).2.2.1) (fun a b => (j.row_ranges a b).2.2.2.2.2.1)
  have ht : E μ (twoBill I J W Z R) =
      (I.deg+1)*P μ Z+(I.deg-1)*P μ W+(J.deg-I.deg)*P μ R := by
    unfold twoBill; simp only [E,P,expProd_mul_left,expProd_add]
  simp only [Covers,price,ht,h₁,h₃,Offer.deg,hI,hJ,W,Z,R,hW,hZ,hR,he.1,he.2.1,he.2.2,ε]
  unfold Duo.booked at hp; grind

end Plays
end Coordinated
