module

public import Coord.Guard

/-! # The private seed of a conditional promise -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

theorem ib_zero : indBool false = 0 := rfl
theorem ib_one : indBool true = 1 := rfl

theorem cmp_single {S : Nat} (o : Bool) (x : World S) (i : Fin S) (v : Atom) :
    up o x (setCoord x i v) ∨ up o (setCoord x i v) x := by
  have h : up false x (setCoord x i v) ∨ up false (setCoord x i v) x := by
    rcases Fin.le_total (x i) v with hv|hv
    · left; intro j; by_cases he : j = i
      · subst j; simpa [orient,setCoord] using hv
      · simp only [setCoord,he,↓reduceIte]; exact Fin.le_refl _
    · right; intro j; by_cases he : j = i
      · subst j; simpa [orient,setCoord] using hv
      · simp only [setCoord,he,↓reduceIte]; exact Fin.le_refl _
  cases o
  · exact h
  · exact h.symm

theorem Joint.shift {p q r : Rat} (hp : unit p) (hq : unit q) (hr : Joint p q r) :
    0 ≤ 13/100*(r-p*q) ∧ 13/100*(r-p*q) ≤ 13/400 := by
  have h0 := Rat.mul_nonneg hp.1 hq.1
  obtain ⟨h1,h2,h3⟩ := hr
  have h4 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_trans h0 h1)
  have h5 := Rat.mul_le_mul_of_nonneg_left h3 hp.1
  have h6 : 0 ≤ (r-1/2)*(r-1/2) := by
    by_cases he : 0 ≤ r-1/2
    · exact Rat.mul_nonneg he he
    · have he' : 0 ≤ 1/2-r := by grind
      have := Rat.mul_nonneg he' he'; grind
  grind

structure Private (S : Nat) where
  i : Fin S
  y : Obs S

namespace Private
variable {S : Nat} {c : Scope S} {o : Bool} {X : Private S} {μ : Law S}
variable {Y B : Obs S} {i : Fin S} {x : World S}

structure Ready (X : Private S) (c : Scope S) (o : Bool) : Prop where
  old : Good c o X.y
  prior : X.i.val < c.size
  raw : c.bits X.i = none
  free : ∀ x v, X.y (setCoord x X.i v) = X.y x

theorem Ready.next (h : X.Ready c o) : X.Ready c.next o :=
  ⟨h.old.next,Nat.lt_succ_of_lt h.prior,h.raw,h.free⟩

theorem birth (hi : c.fresh i) (hY : Good c o Y) : (Private.mk i Y).Ready c.next o :=
  ⟨hY.next,Nat.lt_succ_of_le (Nat.le_of_eq hi.1),hi.2,hY.visible.free (Nat.le_of_eq hi.1.symm)⟩

def t (X : Private S) : Amount S := fun x => condBias (indBool (X.y x))

def bit (X : Private S) (o : Bool) : Obs S := draw o X.i X.t

def b (X : Private S) (o : Bool) (B : Obs S) : Amount S :=
  avg X.i (fun x => indBool (X.bit o x && B x))

def shift (X : Private S) (μ : Law S) (B : Obs S) :=
  13/100*(P μ (fun x => X.y x && B x)-P μ X.y * P μ B)

theorem Ready.shift_ok (h : X.Ready c o) (hm : IsLaw μ) (hB : Good c o B) :
    0 ≤ X.shift μ B ∧ X.shift μ B ≤ 13/400 :=
  Joint.shift (P_unit hm _) (P_unit hm _) (Joint.of_good hm h.old hB)

theorem t_bounds (X : Private S) (x : World S) : 45/100 ≤ X.t x ∧ X.t x ≤ 58/100 := by
  unfold t; cases X.y x <;> decide +kernel

theorem Ready.level (h : X.Ready c o) : Level c o X.t := by
  refine ⟨fun x y he => by simp only [t,h.old.visible x y he],?_,?_⟩
  · intro x y he
    have := h.old.ind.rising x y he
    unfold t condBias; grind
  · intro x; have := X.t_bounds x; unfold unit; grind

theorem Ready.good (h : X.Ready c o) : Good c o (X.bit o) := by
  refine ⟨?_,fun x y he => raw_order (he X.i) (h.level.rising x y he)⟩
  intro x y he
  have he' := he X.i h.prior
  rw [h.raw] at he'
  unfold bit draw; rw [h.level.visible x y he,show x X.i = y X.i from he']

theorem Ready.b_level (h : X.Ready c o) (hB : Good c o B) : Level c o (X.b o B) :=
  avg_good X.i (h.good.and hB).ind

theorem Ready.avg_bit (h : X.Ready c o) (x : World S) :
    avg X.i (fun w => indBool (X.bit o w)) x = X.t x := by
  refine Eq.trans (avg_draw (u:=X.t) (i:=X.i) (h.level.range x)
    (fun v => by simp only [t,h.free]) o) ?_
  unfold t; cases X.y x <;> decide +kernel

theorem Ready.prob (h : X.Ready c o) (hm : IsLaw μ) (hu : μ X.i = unifLaw) :
    P μ (X.bit o) = condBias (P μ X.y) := by
  have h1 := E_avg hm hu (fun w => indBool (X.bit o w))
  have h2 : P μ (X.bit o) = E μ X.t := h1.symm.trans (expProd_congr μ _ _ h.avg_bit)
  rw [h2]
  have he : ∀ x, X.t x = 45/100 + 13/100*indBool (X.y x) := by intro x; unfold t condBias; grind
  unfold E; rw [expProd_congr μ _ _ he,expProd_add,expProd_const μ hm,expProd_mul_left]
  unfold P condBias; grind

theorem Ready.b_bound (h : X.Ready c o) (B : Obs S) (x : World S) : X.b o B x ≤ 58/100 := by
  refine Rat.le_trans ?_ (X.t_bounds x).2
  rw [←h.avg_bit]
  apply avg_mono; intro v
  exact ib_imp.mpr (fun he => (Bool.and_eq_true _ _ |>.mp he).1)

theorem Ready.b_full (h : X.Ready c o) (hB : Good c o B)
    (hj : X.bit o x = false) (hb : B x = true) : X.b o B x = X.t x := by
  rw [←h.avg_bit]
  apply sumFinRat_congr; intro v
  have he : (X.bit o (setCoord x X.i v) && B (setCoord x X.i v)) = X.bit o (setCoord x X.i v) := by
    cases hv : X.bit o (setCoord x X.i v)
    · rfl
    · rcases cmp_single o x X.i v with hu|hu
      · rw [hB.rising _ _ hu hb]; rfl
      · have := h.good.rising _ _ hu hv; rw [hj] at this; contradiction
  simp only [he]

theorem Ready.cancel (h : X.Ready c o) (hm : IsLaw μ) (hu : μ X.i = unifLaw) (B : Obs S) :
    E μ (fun x => X.b o B x * indBool (X.bit o x)) =
    E μ (fun x => X.t x * indBool (X.bit o x && B x)) := by
  refine Eq.trans (E_avg hm hu _).symm (Eq.trans ?_ (E_avg hm hu _))
  apply expProd_congr; intro x
  rw [avg_mul X.i (X.b o B) (fun x => indBool (X.bit o x)) x (avg_invariant _ _ x),
      avg_mul X.i X.t (fun x => indBool (X.bit o x && B x)) x
        (fun v => by simp only [t,h.free]),h.avg_bit]
  exact Rat.mul_comm ..

theorem Ready.b_mean (h : X.Ready c o) (hm : IsLaw μ) (hu : μ X.i = unifLaw) (hB : Good c o B) :
    E μ (fun x => indBool (!(X.bit o x || B x)) * X.b o B x) =
      P μ (fun x => X.bit o x && B x) - condBias (P μ X.y) * P μ B - X.shift μ B := by
  have hh : E μ (X.b o B) = P μ (fun x => X.bit o x && B x) := E_avg hm hu _
  have hc := h.cancel hm hu B
  have he : ∀ x, indBool (!(X.bit o x || B x)) * X.b o B x =
      X.b o B x - X.b o B x * indBool (X.bit o x) + X.t x * indBool (X.bit o x && B x) -
      (45/100*indBool (B x) + 13/100*indBool (X.y x && B x)) := by
    intro x
    have hf := h.b_full hB (x:=x)
    have ht : X.t x = 45/100 + 13/100*indBool (X.y x) := by unfold t condBias; grind
    rw [ib_and (X.y x)]
    cases a : X.bit o x <;> cases b : B x <;>
      simp only [a,b,Bool.false_or,Bool.true_or,Bool.false_and,Bool.true_and,
        Bool.not_true,Bool.not_false,ib_zero,ib_one] at hf ⊢ <;> grind
  unfold E at *
  rw [expProd_congr μ _ _ he,expProd_sub,expProd_add,expProd_add,expProd_sub,
    expProd_mul_left,expProd_mul_left,hh,hc]
  unfold shift P condBias; grind

end Private
end Coordinated
