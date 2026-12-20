module

public import Coord.Nominal

/-! # Charging restorations to one common law -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells SplineCore SplitPricePinning

/-- A pin or the small tilt is chosen once for the whole network. -/
structure Change (S : Nat) where
  t : Rat
  pins : Fin S → Bool
  nonneg : 0 ≤ t
  small : t ≤ 1 / 10000000000000000000000000000

variable {S : Nat} {μ : Law S} {b : Amount S} {k : Rat}

theorem E_bound (hm : IsLaw μ) (hb : Bounded b k) :
    -k ≤ E μ b ∧ E μ b ≤ k := by
  have h1 := expProd_mono μ (fun i => (hm i).1) (fun _ => -k) b (fun x => (hb x).1)
  have h2 := expProd_mono μ (fun i => (hm i).1) b (fun _ => k) (fun x => (hb x).2)
  rw [expProd_const μ hm] at h1 h2
  exact ⟨h1,h2⟩

theorem tilt_delta (t : Rat) (f : Atom → Rat) :
    sumFinRat (fun v => (unifLaw v - tiltLaw t v)*f v) =
      t*(f ⟨0,by decide⟩ - f ⟨46699999999999999999999,by decide⟩) := by
  let x : Atom := ⟨0,by decide⟩
  let y : Atom := ⟨46699999999999999999999,by decide⟩
  have he : ∀ v, (unifLaw v - tiltLaw t v)*f v =
      (if v=x then 1 else 0)*(t*f v) - (if v=y then 1 else 0)*(t*f v) := by
    intro v
    have h1 : v=x ↔ v.val = 0 := Fin.ext_iff
    have h2 : v=y ↔ v.val = 46699999999999999999999 := Fin.ext_iff
    simp only [unifLaw,tiltLaw,h1,h2]
    split <;> split <;> first | grind | contradiction
  rw [sumFinRat_congr _ _ he,sumFinRat_sub,sum_indicator x (fun v => t*f v),
    sum_indicator y (fun v => t*f v)]
  unfold x y; grind

theorem list_sum_nn {α : Type} {f : α → Rat} (hf : ∀ x, 0 ≤ f x) (l : List α) :
    0 ≤ sumListRat f l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x xs ih => rw [sumListRat]; have := hf x; grind

namespace Change

def law (d : Change S) : Law S := seedLaw d.t d.pins
def weight (d : Change S) : Tax S := fun i => d.t + indBool (d.pins i)
def tax (d : Change S) : Tax S := fun i => 50000*d.weight i

theorem isLaw (d : Change S) : IsLaw d.law :=
  seedLaw_isProb d.nonneg (by have := d.small; grind) d.pins

theorem weight_nn (d : Change S) (i : Fin S) : 0 ≤ d.weight i := by
  have := d.nonneg; have := (ib_range (d.pins i)).1
  unfold weight; grind

theorem tax_bounds (d : Change S) (i : Fin S) : 0 ≤ d.tax i ∧ d.tax i ≤ 100000 := by
  have := d.nonneg; have := d.small; have ⟨_,h⟩ := ib_range (d.pins i)
  have := d.weight_nn i; unfold tax; unfold weight at *; grind

theorem tax_nn (d : Change S) (i : Fin S) : 0 ≤ d.tax i := (d.tax_bounds i).1

theorem step (d : Change S) (l : List (Fin S)) (i : Fin S) (hk : 0 ≤ k) (hb : Bounded b k) :
    let e := E (restore d.law (i::l)) b - E (restore d.law l) b;
    -(2*k*d.weight i) ≤ e ∧ e ≤ 2*k*d.weight i := by
  intro e
  have nn := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat) ≤ 2) hk) (d.weight_nn i)
  by_cases h : i ∈ l
  · have he : restore d.law (i::l) = restore d.law l := by
      funext j; by_cases hj : j=i <;> simp [restore,hj,h]
    unfold e; rw [he]; grind
  have hm := restore_prob d.isLaw l
  cases hp : d.pins i
  · have hi : restore d.law l i = tiltLaw d.t := by simp [restore,h,law,seedLaw,hp]
    have he : e = E (restore d.law l)
        (fun x => d.t*(b (setCoord x i ⟨0,by decide⟩) -
          b (setCoord x i ⟨46699999999999999999999,by decide⟩))) := by
      unfold e E
      rw [restore_cons,expProd_swap_law _ hm,hi]
      exact expProd_congr _ _ _ (fun x => tilt_delta _ (fun v => b (setCoord x i v)))
    rw [he]
    apply E_bound hm; intro x
    have h₀ := hb (setCoord x i ⟨0,by decide⟩)
    have h₁ := hb (setCoord x i ⟨46699999999999999999999,by decide⟩)
    obtain ⟨hl,hu⟩ := h₀
    obtain ⟨ml,mu⟩ := h₁
    have a := Rat.mul_le_mul_of_nonneg_left hl d.nonneg
    have b := Rat.mul_le_mul_of_nonneg_left hu d.nonneg
    have c := Rat.mul_le_mul_of_nonneg_left ml d.nonneg
    have f := Rat.mul_le_mul_of_nonneg_left mu d.nonneg
    simp only [weight,hp,ib_zero]; grind
  · have h₀ := E_bound hm hb
    have h₁ := E_bound (restore_prob d.isLaw (i::l)) hb
    have hh := Rat.mul_nonneg hk d.nonneg
    unfold e; simp only [weight,hp,ib_one]; grind

theorem difference (d : Change S) (l : List (Fin S)) (hk : 0 ≤ k) (hb : Bounded b k) :
    (E (restore d.law l) b - E d.law b).abs ≤ 2*k*sumListRat d.weight l := by
  induction l with
  | nil => rw [restore_nil,sumListRat]; simp [Rat.abs]; grind
  | cons i l ih =>
    have hd := d.step l i hk hb
    rw [sumListRat]
    unfold Rat.abs at ih ⊢
    dsimp only at hd
    grind

theorem signal (d : Change S) (l : List (Fin S)) (Y : Obs S) :
    (P (restore d.law l) Y - P d.law Y).abs ≤ 2*sumListRat d.weight l := by
  have h : Bounded (fun x => indBool (Y x)) 1 := by
    intro x; have := ib_range (Y x); unfold unit at this; grind
  have h1 := d.difference l (by decide : (0:Rat) ≤ 1) h
  rw [Rat.mul_one] at h1; exact h1

theorem cell (d : Change S) (l : List (Fin S)) (A : Cell S) :
    (A.price (restore d.law l) - A.price d.law).abs ≤ 4224*sumListRat d.weight l := by
  have h0 := list_sum_nn d.weight_nn l
  cases A with
  | done Y =>
    have hp := P_unit (restore_prob d.isLaw l) Y
    have hq := P_unit d.isLaw Y
    have := h_lipschitz hp.1 hp.2 hq.1 hq.2; have := d.signal l Y
    simp only [Cell.price]; grind
  | due _ I =>
    have := I.r.credit_lip (P_unit (restore_prob d.isLaw l) I.proxy) (P_unit d.isLaw I.proxy)
    have := d.signal l I.proxy
    simp only [Cell.price,Offer.price]; grind
  | _ => simp only [Cell.price,Rat.sub_self,Rat.abs_zero]; grind

end Change
end Coordinated
