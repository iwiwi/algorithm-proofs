module

public import Coord.Play

/-! # Ordered draws and estimates for their means -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells SplineCore

variable {S : Nat} {c : Scope S} {o : Bool} {i : Fin S} {μ : Law S}
variable {Y Z : Obs S} {u v : Amount S} {p q : Rat}

def coin (o : Bool) (i : Fin S) (p : Rat) := draw o i (fun _ => p)

theorem coin_good (hi : c.fresh i) (o : Bool) (hp : unit p) :
    Good c.next o (coin o i p) := level_draw hi (Level.const c o hp)

theorem coin_prob (hm : IsLaw μ) (hu : μ i = unifLaw) (hi : c.fresh i)
    (o : Bool) (hp : unit p) (he : exactGrid p) : P μ (coin o i p) = p :=
  (draw_exact hm hu hi (u:=fun _ => p) (fun _ _ _ => rfl) (fun _ => hp) (fun _ => he) o).trans
    (E_same hm p)

theorem coin_le (o : Bool) (i : Fin S) (x : World S) (hp : p ≤ q) :
    coin o i p x ≤ coin o i q x :=
  draw_le o i (u:=fun _ => p) (v:=fun _ => q) (x:=x) hp

theorem draw_above (o : Bool) (i : Fin S) {x : World S} {b : Bool}
    (he : indBool b ≤ u x) : b ≤ draw o i u x := by
  have := draw_le o i (u:=fun _ => indBool b) (v:=u) (x:=x) he
  exact (raw_bool o (x i) b) ▸ (show raw o (x i) (indBool b) ≤ draw o i u x from this)

theorem draw_below (o : Bool) (i : Fin S) {x : World S} {b : Bool}
    (he : u x ≤ indBool b) : draw o i u x ≤ b := by
  have := draw_le o i (u:=u) (v:=fun _ => indBool b) (x:=x) he
  exact (raw_bool o (x i) b) ▸ (show draw o i u x ≤ raw o (x i) (indBool b) from this)

theorem unit_order {r t : Rat} (hr : unit r) (ht : unit t) (a : Bool) :
    unit (if a then r else t) := by cases a; exact ht; exact hr

theorem Level.times (hu : Level c o u) (hp : unit p) : Level c o (fun x => p*u x) := by
  refine ⟨fun x y he => by rw [hu.visible x y he],
    fun x y he => Rat.mul_le_mul_of_nonneg_left (hu.rising x y he) hp.1,?_⟩
  intro x; have h := hu.range x
  have h' := Rat.mul_le_mul_of_nonneg_left h.2 hp.1
  exact ⟨Rat.mul_nonneg hp.1 h.1,by have := hp.2; grind⟩

theorem Level.high (hu : Level c o u) (hY : Good c o Y) :
    Level c o (fun x => if Y x then 1 else u x) := by
  refine ⟨fun x y he => by rw [hu.visible x y he,hY.visible x y he],?_,
    fun x => unit_order (by unfold unit; decide +kernel) (hu.range x) (Y x)⟩
  intro x y he; have hy := hY.rising x y he
  cases a : Y x <;> cases b : Y y <;> simp only [a,b,↓reduceIte,Bool.false_eq_true] at hy ⊢
  · exact hu.rising x y he
  · exact (hu.range x).2
  · contradiction
  · exact Rat.le_refl

theorem Level.low (hu : Level c o u) (hY : Good c o Y) :
    Level c o (fun x => if Y x then u x else 0) := by
  refine ⟨fun x y he => by rw [hu.visible x y he,hY.visible x y he],?_,
    fun x => unit_order (hu.range x) (by unfold unit; decide +kernel) (Y x)⟩
  intro x y he; have hy := hY.rising x y he
  cases a : Y x <;> cases b : Y y <;> simp only [a,b,↓reduceIte,Bool.false_eq_true] at hy ⊢
  · exact Rat.le_refl
  · exact (hu.range y).1
  · contradiction
  · exact hu.rising x y he

theorem Level.choose (hu : Level c o u) (hv : Level c o v) (hY : Good c o Y)
    (hle : ∀ x, u x ≤ v x) :
    Level c o (fun x => if Y x then v x else u x) := by
  refine ⟨fun x y he => by rw [hu.visible x y he,hv.visible x y he,hY.visible x y he],?_,
    fun x => unit_order (hv.range x) (hu.range x) (Y x)⟩
  intro x y he; have hy := hY.rising x y he
  cases a : Y x <;> cases b : Y y <;> simp only [a,b,↓reduceIte,Bool.false_eq_true] at hy ⊢
  · exact hu.rising x y he
  · exact Rat.le_trans (hu.rising x y he) (hle _)
  · contradiction
  · exact hv.rising x y he

theorem Level.mean (hu : Level c o u) (hm : IsLaw μ) (hun : μ i = unifLaw) (hi : c.fresh i) :
    Near (P μ (draw o i u)) (E μ u) := draw_mean hm hun hi hu.visible hu.range o

theorem Level.price (hu : Level c o u) (hm : IsLaw μ) (hun : μ i = unifLaw) (hi : c.fresh i) :
    h (E μ u) ≤ h (P μ (draw o i u)) + 64*grain :=
  (hu.mean hm hun hi).price (P_unit hm _) (E_unit hm hu.range)

theorem E_high (μ : Law S) (Y : Obs S) (u : Amount S) :
    E μ (fun x => if Y x then 1 else u x) =
    P μ Y + E μ (fun x => indBool (!Y x) * u x) := by
  unfold E P
  rw [←expProd_add]; apply expProd_congr; intro x
  cases Y x <;> simp [indBool] <;> grind

theorem E_high_const (hm : IsLaw μ) (Y : Obs S) (a : Rat) :
    E μ (fun x => if Y x then 1 else a) = P μ Y + a*(1-P μ Y) := by
  rw [E_high μ Y (fun _ => a),←P_not hm]
  unfold E P
  rw [←expProd_mul_left]
  exact congrArg (_ + ·) (expProd_congr μ _ _ (fun x => Rat.mul_comm ..))

theorem E_low (μ : Law S) (Y : Obs S) (u : Amount S) :
    E μ (fun x => if Y x then u x else 0) =
    E μ (fun x => indBool (Y x) * u x) := by
  apply expProd_congr; intro x; cases Y x <;> simp [indBool]

theorem E_scale (μ : Law S) (Y : Obs S) (a : Rat) (u : Amount S) :
    E μ (fun x => indBool (Y x) * (a*u x)) =
    a * E μ (fun x => indBool (Y x)*u x) := by
  unfold E; rw [←expProd_mul_left]; apply expProd_congr; intro x; grind

end Coordinated
