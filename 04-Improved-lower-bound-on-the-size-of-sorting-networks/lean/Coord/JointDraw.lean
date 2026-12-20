module

public import Coord.Quantile

/-! # A common exact grid for the six remaining two-promise rules -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells Cell SplineCore

namespace Duo

def low (j : Duo) (a b : Bool) : Rat :=
  if a then (if b then 1 else j.row.l) else (if b then j.row.m else j.row.b)

def high (j : Duo) (a b : Bool) : Rat := if a || b then 1 else j.row.a

/-- True when the second input receives the larger of the two bits. -/
def sends (j : Duo) (a b : Bool) : Bool :=
  if j = .WA then (!a) && b else !(a && !b)

def other (j : Duo) (a b : Bool) : Rat :=
  if j.sends a b then j.high a b else j.low a b

theorem row_ranges (j : Duo) (a b : Bool) :
    unit (j.low a b) ∧ unit (j.high a b) ∧ unit (j.other a b) ∧
    exactGrid (j.low a b) ∧ exactGrid (j.high a b) ∧ exactGrid (j.other a b) ∧
    j.low a b ≤ j.high a b := by
  unfold exactGrid unit
  cases j <;> cases a <;> cases b <;> decide +kernel

theorem row_monotone (j : Duo) :
    ∀ a b d e : Bool, a ≤ d → b ≤ e →
      j.low a b ≤ j.low d e ∧ j.high a b ≤ j.high d e := by
  cases j <;> decide +kernel

theorem allocate (j : Duo) (a b l h : Bool) (he : l ≤ h) (hf : a = true → b = true → l = true)
    (hg : (a || b) = true → h = true) :
    let u := if j.sends a b then l else h
    let v := if j.sends a b then h else l
    a ≤ u ∧ b ≤ v ∧ l = (u && v) ∧ h = (u || v) := by
  revert he hf hg
  cases j <;> cases a <;> cases b <;> cases l <;> cases h <;> decide +kernel

def mean (f : Bool → Bool → Rat) (p q r : Rat) :=
  f false false*(1-p-q+r)+f true false*(p-r)+f false true*(q-r)+f true true*r

theorem means (j : Duo) (p q r : Rat) :
    mean j.low p q r = j.small p q r ∧ mean j.high p q r = j.large p q r ∧
    mean j.other p q r = j.right p q r := by
  cases j <;> simp [mean,low,high,other,sends,small,large,right,row] <;> grind

variable {S : Nat} {c : Scope S} {o : Bool} {i : Fin S} {μ : Law S}
variable {Y Z : Obs S}

theorem eval (hm : IsLaw μ) (Y Z : Obs S) (f : Bool → Bool → Rat) :
    E μ (fun x => f (Y x) (Z x)) =
      mean f (P μ Y) (P μ Z) (P μ (fun x => Y x && Z x)) := by
  unfold mean E P
  have h : (1:Rat) = expProd μ (fun _ => 1) := (expProd_const μ hm _).symm
  rw [h,←expProd_sub,←expProd_sub,←expProd_add,←expProd_sub,←expProd_sub,
    ←expProd_mul_left,←expProd_mul_left,←expProd_mul_left,←expProd_mul_left,
    ←expProd_add,←expProd_add,←expProd_add]
  apply expProd_congr; intro x; dsimp only
  cases Y x <;> cases Z x <;> simp [indBool] <;> grind

def out (o : Bool) (i : Fin S) (Y Z : Obs S) (f : Bool → Bool → Rat) : Obs S :=
  draw o i (fun x => f (Y x) (Z x))

theorem expected (hy : Good c o Y) (hz : Good c o Z) (hi : c.fresh i)
    (hm : IsLaw μ) (hun : μ i = unifLaw) {f : Bool → Bool → Rat}
    (hu : ∀ a b, unit (f a b)) (he : ∀ a b, exactGrid (f a b)) :
    P μ (out o i Y Z f) = mean f (P μ Y) (P μ Z) (P μ (fun x => Y x && Z x)) := by
  unfold out
  rw [draw_exact hm hun hi _ (fun x => hu _ _) (fun x => he _ _) o,eval hm]
  intro x y h; simp only [hy.visible x y h,hz.visible x y h]

theorem good_out (hy : Good c o Y) (hz : Good c o Z) (hi : c.fresh i)
    {f : Bool → Bool → Rat}
    (hu : ∀ a b, unit (f a b)) (he : ∀ a b d e, a ≤ d → b ≤ e → f a b ≤ f d e) :
    Good c.next o (out o i Y Z f) := by
  apply level_draw hi
  refine ⟨?_,fun x y h => he _ _ _ _ (hy.rising x y h) (hz.rising x y h),fun x => hu _ _⟩
  intro x y h; simp only [hy.visible x y h,hz.visible x y h]

theorem ordered (j : Duo) (o : Bool) (i : Fin S) (Y Z : Obs S) (x : World S) :
    let w := out o i Y Z j.low x
    let v := out o i Y Z j.high x
    let a := if j.sends (Y x) (Z x) then w else v
    let b := out o i Y Z j.other x
    Y x ≤ a ∧ Z x ≤ b ∧ w = (a && b) ∧ v = (a || b) := by
  have he : out o i Y Z j.low x ≤ out o i Y Z j.high x :=
    raw_order (o:=o) (x:=x i) (y:=x i) (Fin.le_refl _) (j.row_ranges (Y x) (Z x)).2.2.2.2.2.2
  have hf : Y x = true → Z x = true → out o i Y Z j.low x = true :=
    fun a b => by simp [out,draw,low,a,b,raw_one]
  have hg : (Y x || Z x) = true → out o i Y Z j.high x = true :=
    fun e => by simp only [out,draw,high,e,↓reduceIte,raw_one]
  have hd : out o i Y Z j.other x =
      if j.sends (Y x) (Z x) then out o i Y Z j.high x else out o i Y Z j.low x := by
    simp only [out,draw,other]
    split <;> rfl
  rw [hd]; exact allocate j _ _ _ _ he hf hg

end Duo
end Coordinated
