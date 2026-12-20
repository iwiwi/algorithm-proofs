module

public import Coord.Play

/-! # Comparison of settled, fresh and paired wires -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells SplineCore Cell

namespace Plays
variable {S : Nat} {c : Scope S} {o : Bool} {i : Fin S} {Y Z : Obs S}

theorem settled (hy : Good c o Y) (hz : Good c o Z) :
    Play (.done Y) (.done Z) (.done (fun x => Y x && Z x)) (.done (fun x => Y x || Z x))
      .null .null [] 0 := by
  refine ⟨fun x => indBool (Y x != Z x),?_,?_,?_⟩
  · intro x l u p q hl hu _ _
    refine ⟨Y x,Z x,rfl,rfl,hl,hu,?_⟩
    simp only [debt,Rat.add_zero]; exact Rat.le_refl
  · intro x; have := ib_range (Y x != Z x); unfold unit at *; grind
  · intro μ hm _
    have h1 := P_unit hm Y
    have h2 := P_unit hm Z
    have h3 := Joint.of_good hm hy hz
    have hc := pool_local h1.1 h1.2 h2.1 h2.2 h3.1 h3.2.1 h3.2.2
    have hb : E μ (fun x => indBool (Y x != Z x)) =
        P μ (fun x => Y x || Z x) - P μ (fun x => Y x && Z x) := by
      simp only [E,diff_sum,expProd_sub,P]
    simp only [Covers,price,hb,P_or]; grind

theorem FF : Play (free (S:=S)) free (.pair false) null null null [] := by
  refine ⟨fun _ => 0,?_,fun _ => by dsimp only; decide +kernel,?_⟩
  · intro x l u p q hl _ _ _
    have h : l ≤ u := hl
    refine ⟨l,u,trivial,trivial,(bit_and_zero h).symm,(bit_or_one h).symm,?_⟩
    rw [diff_le h]; simp only [debt,id_bit]; grind
  · intro μ hm _; simp only [Covers,price,E_same hm,ε]; grind

theorem FZ (Y : Obs S) :
    Play .free (.done Y) (.due true (unlimited (fun x => !(Y x)))) (.due false (unlimited Y))
      null null [] := by
  refine ⟨fun _ => -1,?_,fun _ => by dsimp only; decide +kernel,?_⟩
  · intro x l u p q hl hu _ _
    refine ⟨if Y x then l else u,Y x,trivial,rfl,?_⟩
    simp only [ok,id_bit,inv_bit,unlimited,debt,Offer.deg,Role.deg] at hl hu ⊢
    revert hl hu; generalize Y x = y
    cases l <;> cases u <;> cases y <;> decide +kernel
  · intro μ hm _
    have hp := pair_arbitrary (P_unit hm Y)
    simp only [Covers,price,E_same hm,Offer.price,unlimited,Role.credit,P_not hm,V,G,ε]
    grind

theorem PF {J B : Obs S} (a b : Bank S) (l : List (Fin S))
    (he : ∀ x, (!B x) ≤ J x) (hd : ∀ {μ : Law S}, IsLaw μ → Uniform μ l → P μ J = s) :
    Play (.pair false) free (.due true (simple .C B a)) (.done J)
      (.due false (simple .R J b)) null l := by
  refine ⟨fun x => indBool (J x) - 2,?_,?_,?_⟩
  · intro x w u p q hw hu hp _
    have h : w ≤ J x := by
      have h1 := he x
      change B x ≤ !w at hw
      exact fun hl => h1 (by rw [hl] at hw; cases hb : B x; rfl; cases hw hb)
    have h2 : J x ≤ p := hp
    refine ⟨w,J x,fun e => h2 (h e),trivial,(bit_and_zero h).symm,
      (show u = J x from hu).trans (bit_or_one h).symm,?_⟩
    rw [diff_le h]
    simp only [debt,id_bit,inv_bit,simple,Offer.deg,Role.deg,Simple.deg,ib_flip]; grind
  · intro x; have := ib_range (J x); unfold unit at *; grind
  · intro μ hm hu
    have he' : E μ (fun x => indBool (J x) - 2) = s-2 := by
      simp only [E,expProd_sub,expProd_const μ hm]; rw [←hd hm hu]
    have h1 := Estimates.PF
    simp only [Covers,price,Offer.price,simple,Role.credit,he',hd hm hu,ε]
    grind

theorem PP {J : Obs S} (a b : Bank S) (l : List (Fin S))
    (hd : ∀ {μ : Law S}, IsLaw μ → Uniform μ l → P μ J = g) :
    Play (.pair false) (.pair false) (.due true (simple .C (fun x => !J x) a))
      (.done J) (.due false (simple .H J b)) (.due false (simple .H J b)) l := by
  refine ⟨fun _ => -2,?_,fun _ => by dsimp only; decide +kernel,?_⟩
  · intro x w u p q hw hu hp hq
    have h : w ≤ J x := by
      change (!J x) ≤ !w at hw
      cases hj : J x <;> rw [hj] at hw <;> cases w <;> revert hw <;> decide
    have h2 : J x ≤ p := hp
    refine ⟨w,J x,fun e => h2 (h e),hq,(bit_and_zero h).symm,
      (show u = J x from hu).trans (bit_or_one h).symm,?_⟩
    rw [diff_le h]
    simp only [debt,id_bit,inv_bit,simple,Offer.deg,Role.deg,Simple.deg,ib_flip]; grind
  · intro μ hm hu
    have h1 := Estimates.PP
    simp only [Covers,price,Offer.price,simple,Role.credit,E_same hm,hd hm hu,ε]
    grind

end Plays
end Coordinated
