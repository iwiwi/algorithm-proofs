module

public import Coord.Endpoint

/-! # Monotone responses on an arbitrary earlier signal -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

theorem up_same {S : Nat} (o : Bool) (x : World S) : up o x x :=
  fun _ => Fin.le_refl _

theorem Level.neg {S : Nat} {u : Amount S} {c : Scope S} {o : Bool} (h : Level c o u) :
    Level c (!o) (fun x => 1-u x) := by
  refine ⟨fun x y he => by rw [h.visible _ _ he],?_,?_⟩
  · intro x y he
    have hu := up_flip he
    rw [Bool.not_not] at hu
    have := h.rising _ _ hu; grind
  · intro x; have := h.range x; unfold unit at *; grind

structure Guard (S : Nat) where
  t : Triple S
  a : Shape

namespace Guard
variable {S : Nat} {c : Scope S} {o : Bool} {d : Rat} {J : Guard S} {μ : Law S}
variable {Y : Obs S} {x y : World S}

structure Fits (J : Guard S) (c : Scope S) (o : Bool) (d : Rat) : Prop where
  legal : J.t.Legal c
  rule : J.a.valid (J.t.a.bias c o) (J.t.b.bias c o) (J.t.e.bias c o)
  mean : J.a.mass (J.t.a.bias c o) (J.t.b.bias c o) (J.t.e.bias c o) = d
  pos : 0 < d
  small : d < 1

def bit (J : Guard S) (c : Scope S) (o : Bool) : Obs S :=
  fun x => J.t.val c o x J.a.test

def dual (J : Guard S) : Guard S := ⟨J.t.dual,J.a.dual⟩

theorem bit_next (J : Guard S) (c : Scope S) (o : Bool) : J.bit c.next o = J.bit c o := by
  funext x; simp only [bit,Triple.val,Switch.bit_next]

theorem bit_flip (J : Guard S) (c : Scope S) (o : Bool) :
    J.dual.bit c (!o) = fun x => !(J.bit c o x) := by
  funext x; simp only [dual,bit,Triple.dual,Triple.val,Switch.bit_dual,Shape.test_flip]

theorem Fits.dual (h : J.Fits c o d) : J.dual.Fits c (!o) (1-d) := by
  refine ⟨h.legal.dual,?_,?_,by have := h.small; grind, by have := h.pos; grind⟩
  · simp only [Guard.dual,Triple.dual,Switch.bias_dual]
    exact h.rule.dual
  · simp only [Guard.dual,Triple.dual,Switch.bias_dual,Shape.mass_flip,h.mean]

theorem Fits.next (h : J.Fits c o d) : J.Fits c.next o d := by
  refine ⟨h.legal.next,?_,?_,h.pos,h.small⟩
  · simp only [Switch.bias_next]; exact h.rule
  · simp only [Switch.bias_next]; exact h.mean

theorem Fits.good (h : J.Fits c o d) : Good c o (J.bit c o) := by
  have a := h.legal.a.good o
  have b := h.legal.b.good o
  have e := h.legal.e.good o
  refine ⟨?_,fun x y he => J.a.asc_test (a.rising x y he) (b.rising x y he) (e.rising x y he)⟩
  intro x y he; simp only [bit,Triple.val,a.visible x y he,b.visible x y he,e.visible x y he]

theorem Fits.mass (h : J.Fits c o d) (hm : IsLaw μ) (hu : J.t.uniform μ) :
    P μ (J.bit c o) = d :=
  (h.legal.mean o hm hu (fun i j k => indBool (J.a.test i j k))).trans h.mean

theorem Fits.bias_ok (h : J.Fits c o d) :
    unit (J.t.a.bias c o) ∧ unit (J.t.b.bias c o) ∧ unit (J.t.e.bias c o) := by
  have aux : ∀ {a : Switch S}, a.legal c → unit (a.bias c o) := by
    intro a ha
    rw [←ha.bit_mass o nominal_ok (fun _ _ => rfl)]
    exact P_unit nominal_ok _
  exact ⟨aux h.legal.a,aux h.legal.b,aux h.legal.e⟩

def table (J : Guard S) (o : Bool) (Y : Obs S) (x : World S) : Table Bool :=
  fun i j k => Y (J.t.patch o x i j k)

theorem table_asc (J : Guard S) (hY : Good c o Y) (x : World S) : asc (J.table o Y x) :=
  fun hi hj hk => hY.rising _ _ (J.t.patch_mono (up_same _ _) hi hj hk)

theorem table_le (J : Guard S) (hY : Good c o Y) (he : up o x y) :
    below (J.table o Y x) (J.table o Y y) :=
  fun i j k => hY.rising _ _ (J.t.patch_mono he (Bool.le_refl i) (Bool.le_refl j) (Bool.le_refl k))

theorem table_visible (J : Guard S) (hY : Good c o Y) (he : c.agree x y) :
    J.table o Y x = J.table o Y y := by
  funext i j k
  exact hY.visible _ _ (J.t.patch_visible o he i j k)

theorem Fits.actual (h : J.Fits c o d) (hY : Good c o Y) (x : World S) :
    J.t.val c o x (J.table o Y x) = Y x :=
  hY.visible _ _ (h.legal.current o x)

theorem Fits.redraw (h : J.Fits c o d) (hm : IsLaw μ) (hu : J.t.uniform μ)
    (F : Table Bool → Table Rat) (Y : Obs S) :
    E μ (fun x => J.t.val c o x (F (J.table o Y x))) =
    E μ (fun x => J.t.mean c o (F (J.table o Y x))) := by
  apply h.legal.sample o hm hu
  intro i hi x z
  have he : J.table o Y (setCoord x i z) = J.table o Y x := by
    funext u v w; simp only [table,h.legal.forget o u v w i hi]
  rw [he]

def upper (J : Guard S) (c : Scope S) (o : Bool) (Y : Obs S) : Amount S :=
  fun x => J.t.val c o x (J.a.response (J.t.a.bias c o) (J.t.b.bias c o)
    (J.t.e.bias c o) (J.table o Y x))

def lower (J : Guard S) (c : Scope S) (o : Bool) (Y : Obs S) : Amount S :=
  fun x => 1 - J.dual.upper c (!o) (fun w => !Y w) x

theorem Fits.upper_ok (h : J.Fits c o d) (hY : Good c o Y) :
    Level c o (J.upper c o Y) := by
  obtain ⟨p,q,r⟩ := h.bias_ok
  have hp := h.mean.symm ▸ h.pos
  refine ⟨?_,?_,fun x => Shape.response_range p q r hp _ _ _ _⟩
  · intro x y he
    simp only [upper,Triple.val,J.table_visible hY he,(h.legal.a.good o).visible _ _ he,
      (h.legal.b.good o).visible _ _ he,(h.legal.e.good o).visible _ _ he]
  · intro x y he
    exact Shape.response_mono p q r hp (J.table_asc hY y) (J.table_le hY he)
      ((h.legal.a.good o).rising x y he) ((h.legal.b.good o).rising x y he)
      ((h.legal.e.good o).rising x y he)

theorem Fits.lower_ok (h : J.Fits c o d) (hY : Good c o Y) :
    Level c o (J.lower c o Y) := by
  have hh := (h.dual.upper_ok hY.neg).neg
  rw [Bool.not_not] at hh; exact hh

theorem Fits.upper_full (h : J.Fits c o d) (hY : Good c o Y)
    (hz : J.bit c o x = false) (hy : Y x = true) : J.upper c o Y x = 1 :=
  Shape.response_full (h.mean.symm ▸ h.pos) (J.table_asc hY x) hz ((h.actual hY x).trans hy)

theorem Fits.lower_zero (h : J.Fits c o d) (hY : Good c o Y)
    (hz : J.bit c o x = true) (hy : Y x = false) : J.lower c o Y x = 0 := by
  unfold lower
  rw [h.dual.upper_full hY.neg (by simp only [bit_flip,hz,Bool.not_true])
    (by simp only [hy,Bool.not_false])]
  decide +kernel

theorem Fits.balance (h : J.Fits c o d) (hY : Good c o Y) (hm : IsLaw μ) (hu : J.t.uniform μ) :
    d * E μ (fun x => (1-indBool (J.bit c o x)) * J.upper c o Y x) =
      (1-d)*P μ (fun x => J.bit c o x && Y x) := by
  let L := fun f => J.a.slack (J.a.response (J.t.a.bias c o) (J.t.b.bias c o) (J.t.e.bias c o) f)
  have hl : E μ (fun x => (1-indBool (J.bit c o x)) * J.upper c o Y x) =
    E μ (fun x => J.t.mean c o (L (J.table o Y x))) := h.redraw hm hu L Y
  have hr : P μ (fun x => J.bit c o x && Y x) =
    E μ (fun x => J.t.mean c o (J.a.charge (J.table o Y x))) := by
    refine Eq.trans (expProd_congr μ _ _ ?_) (h.redraw hm hu J.a.charge Y)
    intro x
    change indBool (J.bit c o x && Y x) = indBool (J.bit c o x) *
      indBool (J.t.val c o x (J.table o Y x))
    rw [h.actual hY x,ib_and]
  rw [hl,hr,←h.mean]
  unfold E
  rw [←expProd_mul_left,←expProd_mul_left]
  exact expProd_congr μ _ _ (fun x => Shape.response_mass h.rule (h.mean.symm ▸ h.pos) (J.table_asc hY x))

theorem Fits.upper_mean (h : J.Fits c o d) (hY : Good c o Y) (hm : IsLaw μ) (hu : J.t.uniform μ) :
    E μ (fun x => indBool (!(J.bit c o x || Y x)) * J.upper c o Y x) =
      P μ (fun x => J.bit c o x && Y x) / d - P μ Y := by
  have h1 := h.balance hY hm hu
  have he : ∀ x, indBool (!(J.bit c o x || Y x)) * J.upper c o Y x =
      (1-indBool (J.bit c o x)) * J.upper c o Y x - indBool (Y x) +
        indBool (J.bit c o x && Y x) := by
    intro x; have hh := h.upper_full hY (x:=x)
    cases a : J.bit c o x <;> cases b : Y x <;> simp [indBool,a,b] at hh ⊢ <;> grind
  unfold E; rw [expProd_congr μ _ _ he,expProd_add,expProd_sub]
  apply rat_mul_right_cancel (Rat.ne_of_gt h.pos)
  have hd := Rat.div_mul_cancel (a:=P μ (fun x => J.bit c o x && Y x)) (Rat.ne_of_gt h.pos)
  unfold E P at *; grind

theorem Fits.lower_mean (h : J.Fits c o d) (hY : Good c o Y) (hm : IsLaw μ) (hu : J.t.uniform μ) :
    E μ (fun x => indBool (J.bit c o x && Y x) * J.lower c o Y x) =
      d*(P μ Y - P μ (fun x => J.bit c o x && Y x))/(1-d) := by
  have h1 := h.dual.balance hY.neg hm hu.dual
  simp only [bit_flip,ib_flip] at h1
  have he : ∀ x, indBool (J.bit c o x && Y x) * J.lower c o Y x =
      indBool (J.bit c o x) -
      (1-(1-indBool (J.bit c o x))) * J.dual.upper c (!o) (fun w => !Y w) x := by
    intro x; have hh := h.lower_zero hY (x:=x)
    unfold lower at *
    cases a : J.bit c o x <;> cases b : Y x <;> simp [indBool,a,b] at hh ⊢ <;> grind
  have hpair : (fun x => (!J.bit c o x) && !Y x) = fun x => !(J.bit c o x || Y x) := by
    funext x; simp
  rw [hpair,P_not hm,P_or,h.mass hm hu] at h1
  unfold E; rw [expProd_congr μ _ _ he,expProd_sub]
  have hn : 1-d ≠ 0 := by have := h.small; grind
  have hp := h.mass hm hu
  apply rat_mul_right_cancel hn; rw [Rat.div_mul_cancel hn]
  unfold E P at *; grind

end Guard
end Coordinated
