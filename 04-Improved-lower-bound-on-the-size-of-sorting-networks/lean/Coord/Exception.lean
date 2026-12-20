module

public import Coord.Play

/-! # Exceptional contacts at a graph cut and at its descendants -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells Cell SplineCore

namespace Plays
variable {S : Nat} {I J : Offer S} {A B L U D F : Cell S}

def Possible (A B L U D F : Cell S) : Prop :=
  ∀ x l u p q, L.ok x l u → U.ok x u l → D.ok x p p → F.ok x q q →
    ∃ a b, A.ok x a p ∧ B.ok x b q ∧ l = (a && b) ∧ u = (a || b)

theorem Possible.cheap (ha : Possible A B L U D F) :
    Play A B L U D F [] 500 := by
  refine ⟨fun _ => -12,?_,fun x => by dsimp only; decide +kernel,?_⟩
  · intro x l u p q hl hu hp hq
    obtain ⟨a,b,h1,h2,h3,h4⟩ := ha x l u p q hl hu hp hq
    refine ⟨a,b,h1,h2,h3,h4,?_⟩
    have h5 := (debt_bounds hl).2
    have h6 := (debt_bounds hu).2
    have h7 := (debt_bounds hp).2
    have h8 := (debt_bounds hq).2
    have h9 := (debt_bounds h1).1
    have h10 := (debt_bounds h2).1
    have h11 := (ib_range (a != b)).1; grind
  · intro μ hm _
    have h1 := (A.price_bounds hm).2; have h2 := (B.price_bounds hm).2
    have h3 := (L.price_bounds hm).1; have h4 := (U.price_bounds hm).1
    have h5 := (D.price_bounds hm).1; have h6 := (F.price_bounds hm).1
    unfold Covers; rw [E_same hm]; grind

def solid (b : Bool) : Cell S := .done (fun _ => b)

theorem abandon {Y : Obs S} (I : Offer S) (h : ∀ x q, B.ok x (Y x) q) :
    Play (.due false I) B (.done Y) (solid true) null null [] 500 := by
  apply Possible.cheap
  intro x l z p q hl hz _ _
  change l = Y x at hl; change z = true at hz
  exact ⟨true,Y x,Bool.le_true _,h x q,hl.trans (Bool.true_and _).symm,
    hz.trans (Bool.true_or _).symm⟩

theorem abandon_due (I J : Offer S) (o : Bool) :
    Play (.due false I) (.due o J) (solid (!o)) (solid true) null null [] 500 := by
  apply abandon (Y:=fun _ => !o)
  intro x q
  change J.fire x ≤ sign o (!o)
  cases o <;> exact Bool.le_true _

theorem abandon_free (I : Offer S) :
    Play (.due false I) free (solid true) (solid true) null null [] 500 :=
  abandon (Y:=fun _ => true) I (fun _ _ => trivial)

theorem abandon_pool (I : Offer S) (Y : Obs S) :
    Play (.due false I) (.done Y) (.done Y) (solid true) null null [] 500 :=
  abandon (Y:=Y) I (fun _ _ => rfl)

theorem abandon_pair (I : Offer S) :
    Play (.due false I) (.pair false) (solid true) (solid true) null (solid true) [] 500 := by
  apply Possible.cheap
  intro x l z p q hl hz _ hq
  change q = true at hq; subst q
  exact ⟨true,true,Bool.le_true _,Bool.le_refl true,hl,hz⟩

theorem cut (I J : Offer S) (k : Bool) :
    Play (.due false I) (.due false J) (solid true) (.due false (marked k)) null null [] 500 := by
  apply Possible.cheap
  intro x l z p q hl hz _ _
  exact ⟨true,true,Bool.le_true _,Bool.le_true _,hl,hz rfl⟩

theorem transfer_cut (I : Offer S) (Y : Obs S) (a : Bank S) {U : Cell S}
    (hu : ∀ x z l, U.ok x z l → z=true) :
    Play (.due false I) (.pair true) (.done Y) U null
      (.due true (simple .H (fun x => !Y x) a)) [] 500 := by
  apply Possible.cheap
  intro x l z p q hl hz _ hq
  exact ⟨true,Y x,Bool.le_true _,hq,(show l = Y x from hl).trans (Bool.true_and _).symm,
    (hu _ _ _ hz).trans (Bool.true_or _).symm⟩

end Plays
end Coordinated
