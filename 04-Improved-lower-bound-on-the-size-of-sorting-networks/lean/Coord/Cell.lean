module

public import Coord.Conditional
public import Coord.Settled

/-! # Boundary cells, their legal completions and their values -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells SplineCore

abbrev Tax (S : Nat) := Fin S → Rat
abbrev Bank (S : Nat) := Tax S → Rat

structure Offer (S : Nat) where
  r : Role
  fire : Obs S
  proxy : Obs S
  reserve : Bank S

variable {S : Nat} {c : Scope S} {o : Bool} {μ : Law S}

def unlimited (Y : Obs S) : Offer S := ⟨.A,Y,Y,fun _ => 0⟩

def promoted (Y : Obs S) (J : Guard S) : Offer S :=
  ⟨.W,Y,Y,fun τ => sumListRat τ J.t.touch⟩

def conditional (X : Private S) (o : Bool) : Offer S :=
  ⟨.X,X.bit o,X.y,fun τ => τ X.i⟩

def simple (j : Simple) (Y : Obs S) (a : Bank S) : Offer S :=
  ⟨.simple j,Y,Y,a⟩

def marked (k : Bool) : Offer S := simple (if k then .K else .C) (fun _ => true)
  (fun _ => if k then 1000 else 2000)

def Offer.deg (I : Offer S) := I.r.deg
def Offer.price (I : Offer S) (μ : Law S) := I.r.credit (P μ I.proxy)

inductive Cell (S : Nat)
  | null
  | free
  | pair (high : Bool)
  | done (Y : Obs S)
  | due (low : Bool) (I : Offer S)

namespace Cell

def ok (x : World S) (u v : Bool) : Cell S → Prop
  | .null | .free => True
  | .pair h => sign h u ≤ sign h v
  | .done Y => u = Y x
  | .due h I => I.fire x ≤ sign h u

def debt (u v : Bool) : Cell S → Rat
  | .pair h => indBool (sign h v) - indBool (sign h u)
  | .due h I => I.deg * indBool (sign h u)
  | _ => 0

def price (μ : Law S) : Cell S → Rat
  | .null => 0
  | .free => V
  | .pair _ => 2*V
  | .done Y => h (P μ Y)
  | .due _ I => I.price μ

def reserve (τ : Tax S) : Cell S → Rat
  | .due _ I => I.reserve τ
  | _ => 0

def value (μ : Law S) (τ : Tax S) (A : Cell S) := A.price μ - A.reserve τ

def reflect (o : Bool) : Cell S → Cell S
  | .null => .null
  | .free => .free
  | .pair h => .pair (sign o h)
  | .done Y => .done (inDir o Y)
  | .due h I => .due (sign o h) I

theorem reflect_twice (A : Cell S) (o : Bool) : (A.reflect o).reflect o = A := by
  cases A <;> simp [reflect,sign_sign]
  funext x; exact sign_sign _ _

theorem reflect_false (A : Cell S) : A.reflect false = A := by cases A <;> rfl

theorem reflect_ok (A : Cell S) (x : World S) (o u v : Bool) :
    (A.reflect o).ok x (sign o u) (sign o v) ↔ A.ok x u v := by
  cases A with
  | pair h => cases o <;> cases h <;> cases u <;> cases v <;> simp only [ok,reflect,sign] <;> decide +kernel
  | done Y => cases o <;> simp [ok,reflect,sign,inDir]
  | due h I => cases o <;> cases h <;> simp [ok,reflect,sign]
  | _ => exact Iff.rfl

theorem reflect_debt (A : Cell S) (o u v : Bool) :
    (A.reflect o).debt (sign o u) (sign o v) = A.debt u v := by
  cases A with
  | pair h => cases o <;> cases h <;> cases u <;> cases v <;> rfl
  | due h I => cases o <;> cases h <;> simp [debt,reflect,sign]
  | _ => rfl

theorem reflect_price (A : Cell S) (hm : IsLaw μ) (o : Bool) :
    (A.reflect o).price μ = A.price μ := by
  cases A with
  | done Y =>
    cases o
    · rfl
    · change h (P μ (fun x => !Y x)) = h (P μ Y)
      rw [P_not hm,h_symm (P_unit hm Y).1 (P_unit hm Y).2]
  | _ => rfl

theorem reflect_reserve (A : Cell S) (o : Bool) (τ : Tax S) :
    (A.reflect o).reserve τ = A.reserve τ := by cases A <;> rfl

theorem reflect_value (A : Cell S) (hm : IsLaw μ) (o : Bool) (τ : Tax S) :
    (A.reflect o).value μ τ = A.value μ τ := by rw [value,value,reflect_price A hm,reflect_reserve]

theorem price_bounds (A : Cell S) (hm : IsLaw μ) :
    0 ≤ A.price μ ∧ A.price μ ≤ 69 := by
  cases A with
  | done Y =>
    have hp := P_unit hm Y
    refine ⟨h_nonneg hp.1 hp.2,?_⟩
    have := h_le_64 hp.1 hp.2; have := hp.2; simp only [price]; grind
  | due _ I => exact I.r.credit_bounds (P_unit hm _)
  | _ => simp only [price]; decide +kernel

theorem debt_bounds {A : Cell S} {x : World S} {u v : Bool} (ha : A.ok x u v) :
    0 ≤ A.debt u v ∧ A.debt u v ≤ 3 := by
  cases A with
  | pair h =>
    have hh := ib_le (show sign h u ≤ sign h v from ha)
    have ⟨_,hp⟩ := ib_range (sign h v)
    have ⟨hq,_⟩ := ib_range (sign h u)
    simp only [debt]; grind
  | due h I =>
    have hd := I.r.deg_bounds
    simp only [debt,Offer.deg]
    cases sign h u <;> simp only [ib_one,ib_zero] <;> grind
  | _ => simp only [debt]; decide +kernel

structure Safe (c : Scope S) (A : Cell S) : Prop where
  floor : ∀ τ : Tax S, (∀ i, 0 ≤ τ i ∧ τ i ≤ 100000) → -100000000 ≤ A.reserve τ
  good : match A with
    | .done Y => Good c false Y
    | .due h I => Good c h I.fire
    | _ => True

theorem Safe.next {A : Cell S} (ha : A.Safe c) : A.Safe c.next := by
  refine ⟨ha.floor,?_⟩
  have h1 := ha.good
  cases A with
  | done | due => exact Good.next h1
  | _ => trivial

end Cell

theorem diff_sum (a b : Bool) :
    indBool (a != b) = indBool (a || b) - indBool (a && b) := by
  cases a <;> cases b <;> decide +kernel

theorem and_or_sum (a b : Bool) :
    indBool a + indBool b = indBool (a && b) + indBool (a || b) := by
  cases a <;> cases b <;> decide +kernel

theorem Near.h {p q : Rat} (hn : Near p q) (hp : unit p) (hq : unit q) :
    (_root_.SplineCore.h p - _root_.SplineCore.h q).abs ≤ 64*grain := by
  have h0 := h_lipschitz hp.1 hp.2 hq.1 hq.2
  unfold Near at hn; unfold Rat.abs at *; grind

end Coordinated
