module

public import Coord.Triple

/-! # Four shapes of simple guard -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

theorem mix_mono {p l l' h h' : Rat} (hp : unit p) (hl : l ≤ l') (hh : h ≤ h') :
    mix p l h ≤ mix p l' h' :=
  by
    have ha := Rat.mul_le_mul_of_nonneg_left hl (show 0 ≤ 1-p by have := hp.2; grind)
    have hb := Rat.mul_le_mul_of_nonneg_left hh hp.1
    unfold mix; grind

theorem mix_flip (p l h : Rat) : mix (1-p) (1-h) (1-l) = 1 - mix p l h := by unfold mix; grind

theorem mix_const (p x : Rat) : mix p x x = x := by unfold mix; grind

theorem mix3_mono {p q r : Rat} (hp : unit p) (hq : unit q) (hr : unit r)
    {f g : Table Rat} (le : ∀ i j k, f i j k ≤ g i j k) :
    mix3 p q r f ≤ mix3 p q r g := by
  unfold mix3
  apply mix_mono hp <;> apply mix_mono hq <;> apply mix_mono hr <;> exact le ..

theorem mix3_const (p q r v : Rat) : mix3 p q r (fun _ _ _ => v) = v := by
  simp only [mix3,mix_const]

theorem mix3_flip (p q r : Rat) (f : Table Rat) :
    mix3 (1-p) (1-q) (1-r) (fun i j k => 1-f (!i) (!j) (!k)) = 1-mix3 p q r f := by
  simp only [mix3,Bool.not_true,Bool.not_false,mix_flip]

theorem mix3_scale (p q r v : Rat) (f : Table Rat) :
    mix3 p q r (fun i j k => f i j k * v) = mix3 p q r f * v := by
  have e (a b c : Rat) : mix a (b*v) (c*v) = mix a b c * v := by unfold mix; grind
  simp only [mix3,e]

def asc (f : Table Bool) : Prop :=
  ∀ {i j k u v w}, i ≤ u → j ≤ v → k ≤ w → f i j k ≤ f u v w

def below (f h : Table Bool) : Prop := ∀ i j k, f i j k ≤ h i j k

inductive Shape where
  | any | all | link | back
  deriving DecidableEq

namespace Shape

def test : Shape → Table Bool
  | .any => fun i j k => i || j || k
  | .all => fun i j k => i && j && k
  | .link => fun i j k => i || (j && k)
  | .back => fun i j k => i && (j || k)

def dual : Shape → Shape
  | .any => .all
  | .all => .any
  | .link => .back
  | .back => .link

def valid (p q r : Rat) : Shape → Prop
  | .any | .all => True
  | .link => p = 1/2 ∧ q = 1/2 ∧ r = 132/1000
  | .back => p = 1/2 ∧ q = 1/2 ∧ r = 868/1000

def mass (a : Shape) (p q r : Rat) := mix3 p q r (fun i j k => indBool (a.test i j k))

theorem asc_test (a : Shape) : asc a.test := by
  unfold asc; cases a <;> decide +kernel

theorem test_flip (a : Shape) (i j k : Bool) :
    a.dual.test (!i) (!j) (!k) = !(a.test i j k) := by
  cases a <;> cases i <;> cases j <;> cases k <;> rfl

theorem valid.dual {a : Shape} {p q r : Rat} (h : a.valid p q r) :
    a.dual.valid (1-p) (1-q) (1-r) := by
  cases a <;> simp only [Shape.dual,valid] at h ⊢ <;> grind

theorem mass_flip (a : Shape) (p q r : Rat) :
    a.dual.mass (1-p) (1-q) (1-r) = 1 - a.mass p q r := by
  have he : ∀ i j k, a.dual.test i j k = !(a.test (!i) (!j) (!k)) := by
    intro i j k; simpa only [Bool.not_not] using a.test_flip (!i) (!j) (!k)
  simp only [mass,he,ib_flip]
  exact mix3_flip p q r (fun i j k => indBool (a.test i j k))

def charge (a : Shape) (f : Table Bool) : Table Rat :=
  fun i j k => indBool (a.test i j k) * indBool (f i j k)

def slack (a : Shape) (u : Table Rat) : Table Rat :=
  fun i j k => (1-indBool (a.test i j k))*u i j k

theorem slack_const (a : Shape) (p q r v : Rat) :
    mix3 p q r (a.slack (fun _ _ _ => v)) = (1-a.mass p q r)*v := by
  unfold slack
  rw [mix3_scale p q r v (fun i j k => 1-indBool (a.test i j k))]
  have e (p x y : Rat) : mix p (1-x) (1-y) = 1-mix p x y := by unfold mix; grind
  simp only [mass,mix3,e]

/-- The five entries are for 000,001,010,011,100. -/
def entries (a b c d e : Rat) : Table Rat :=
  fun i j k => if i then (if j || k then 1 else e)
    else (if j then (if k then d else c) else (if k then b else a))

def dualLink (x y z : Bool) : Table Rat :=
  if x && y then entries 1 1 1 1 1
  else if x then entries (868/1401) 1 (868/1401) 1 (868/1401)
  else if y then entries (22/467) (22/467) 1 1 (1000/1401)
  else if z then entries 0 (22/467) (868/1401) 1 0
  else entries 0 0 0 0 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem dualLink_valid :
    ∀ x y z i j k : Bool, unit (dualLink x y z i j k) ∧
      (z = true → (j = false → x = true) → (k = false → y = true) →
        dualLink x y z i j k = 1) := by
  unfold unit
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem dualLink_mono :
    ∀ x y z i j k : Bool, let v := dualLink x y z i j k
      v ≤ dualLink true y z i j k ∧ v ≤ dualLink x true z i j k ∧
      v ≤ dualLink x y true i j k ∧ v ≤ dualLink x y z true j k ∧
      v ≤ dualLink x y z i true k ∧ v ≤ dualLink x y z i j true := by
  decide +kernel

theorem dualLink_le {x y z i j k a b c u v w : Bool}
    (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ c) (hi : i ≤ u) (hj : j ≤ v) (hk : k ≤ w) :
    dualLink x y z i j k ≤ dualLink a b c u v w := by
  have h : ∀ (f : Bool → Rat) (x a : Bool), x ≤ a → f x ≤ f true → f x ≤ f a := by
    intro f x a h k; cases a
    · have : x = false := by cases x; rfl; exact Bool.noConfusion (h rfl)
      subst x; exact Rat.le_refl
    · exact k
  have h₁ := h (fun r => dualLink r y z i j k) x a hx (dualLink_mono x y z i j k).1
  have h₂ := h (fun r => dualLink a r z i j k) y b hy (dualLink_mono a y z i j k).2.1
  have h₃ := h (fun r => dualLink a b r i j k) z c hz (dualLink_mono a b z i j k).2.2.1
  have h₄ := h (fun r => dualLink a b c r j k) i u hi (dualLink_mono a b c i j k).2.2.2.1
  have h₅ := h (fun r => dualLink a b c u r k) j v hj (dualLink_mono a b c u j k).2.2.2.2.1
  have h₆ := h (fun r => dualLink a b c u v r) k w hk (dualLink_mono a b c u v k).2.2.2.2.2
  exact Rat.le_trans h₁ (Rat.le_trans h₂ (Rat.le_trans h₃ (Rat.le_trans h₄ (Rat.le_trans h₅ h₆))))

theorem dualLink_sum (x y z : Bool) (hx : x ≤ z) (hy : y ≤ z) :
    467*(33*dualLink x y z false false false + 217*dualLink x y z false false true +
    33*dualLink x y z false true false + 217*dualLink x y z false true true +
    33*dualLink x y z true false false) =
    533*(217*indBool x + 33*indBool y + 217*indBool z) := by
  revert hx hy; cases x <;> cases y <;> cases z <;> decide +kernel

def response (p q r : Rat) (f : Table Bool) : Shape → Table Rat
  | .any => fun _ _ _ => mix3 p q r (any.charge f) / any.mass p q r
  | .all => fun _ _ _ => indBool (f true true true)
  | .link => fun _ j k => (467*indBool (f true j k) + 33*indBool (f false true true)
      + 33*indBool (f true true true))/533
  | .back => dualLink (f true false true) (f true true false) (f true true true)

variable {p q r : Rat} {f h : Table Bool} {a : Shape}

theorem response_range (hp : unit p) (hq : unit q) (hr : unit r)
    (hd : 0 < a.mass p q r) (f : Table Bool) (i j k : Bool) :
    unit (a.response p q r f i j k) := by
  cases a
  · have h₁ : 0 ≤ mix3 p q r (any.charge f) := by
      rw [←mix3_const p q r 0]
      apply mix3_mono hp hq hr; intro i j k
      exact Rat.mul_nonneg (ib_range _).1 (ib_range _).1
    have h₂ : mix3 p q r (any.charge f) ≤ any.mass p q r := by
      apply mix3_mono hp hq hr; intro i j k
      dsimp only [charge]
      have h := Rat.mul_le_mul_of_nonneg_left (ib_range (f i j k)).2 (ib_range (any.test i j k)).1
      simpa only [Rat.mul_one] using h
    have hv := Rat.le_of_lt (Rat.inv_pos.mpr hd)
    refine ⟨Rat.mul_nonneg h₁ hv,?_⟩
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h₂ hv) (show any.mass p q r * (any.mass p q r)⁻¹ ≤ 1 by rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hd)]; exact Rat.le_refl)
  · exact ib_range _
  · have h₁ := ib_range (f true j k)
    have h₂ := ib_range (f false true true)
    have h₃ := ib_range (f true true true)
    simp only [response,unit] at *; grind
  · exact (dualLink_valid _ _ _ _ _ _).1

theorem response_mono (hp : unit p) (hq : unit q) (hr : unit r)
    (hd : 0 < a.mass p q r) (he : asc h) (hl : below f h)
    {i j k u v w : Bool} (hi : i ≤ u) (hj : j ≤ v) (hk : k ≤ w) :
    a.response p q r f i j k ≤ a.response p q r h u v w := by
  cases a
  · have hc : mix3 p q r (any.charge f) ≤ mix3 p q r (any.charge h) := by
      apply mix3_mono hp hq hr; intro i j k
      exact Rat.mul_le_mul_of_nonneg_left (ib_le (hl _ _ _)) (ib_range _).1
    exact Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt (Rat.inv_pos.mpr hd))
  · exact ib_le (hl _ _ _)
  · have h₁ := ib_le (show f true j k ≤ h true v w from fun h₁ => he (by decide : true ≤ true) hj hk (hl true j k h₁))
    have h₂ := ib_le (hl false true true)
    have h₃ := ib_le (hl true true true)
    simp only [response]; grind
  · exact dualLink_le (hl _ _ _) (hl _ _ _) (hl _ _ _) hi hj hk

theorem response_full (hd : 0 < a.mass p q r) (hf : asc f)
    {i j k : Bool} (hz : a.test i j k = false) (h₁ : f i j k = true) :
    a.response p q r f i j k = 1 := by
  have he {x y z : Bool} (hx : i ≤ x) (hy : j ≤ y) (hz : k ≤ z) : f x y z = true :=
    ble.mp (hf hx hy hz) h₁
  have ht := he (Bool.le_true _) (Bool.le_true _) (Bool.le_true _)
  cases a
  · simp only [test,Bool.or_eq_false_iff] at hz
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hz
    have hq : any.charge f = fun i j k => indBool (any.test i j k) := by
      funext i j k; simp [charge,he (Bool.false_le i) (Bool.false_le j) (Bool.false_le k),indBool]
    simp only [response,hq]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt hd)
  · simp [response,ht,indBool]
  · have hi : i = false := by cases i <;> simp_all [test]
    subst i
    simp only [response,he (Bool.false_le true) (by exact Bool.le_refl j) (by exact Bool.le_refl k),
      he (Bool.false_le false) (Bool.le_true _) (Bool.le_true _),ht]
    decide +kernel
  · apply (dualLink_valid ..).2 ht
    · intro h; subst j; exact he (Bool.le_true _) (Bool.false_le _) (Bool.le_true _)
    · intro h; subst k; exact he (Bool.le_true _) (Bool.le_true _) (Bool.false_le _)

theorem response_mass (hc : a.valid p q r) (hd : 0 < a.mass p q r) (hf : asc f) :
    a.mass p q r * mix3 p q r (a.slack (a.response p q r f)) =
    (1-a.mass p q r) * mix3 p q r (a.charge f) := by
  cases a
  · simp only [response,slack_const]
    have h := Rat.div_mul_cancel (a := mix3 p q r (any.charge f)) (Rat.ne_of_gt hd)
    grind
  · have eq : all.charge f = fun i j k => indBool (all.test i j k) * indBool (f true true true) := by
      funext i j k
      cases i <;> cases j <;> cases k <;> simp [charge,test,indBool]
    simp only [response,slack_const,eq,mix3_scale p q r (indBool (f true true true))
      (fun i j k => indBool (all.test i j k))]
    unfold mass; grind
  · obtain ⟨rfl,rfl,rfl⟩ := hc
    have hm : link.mass (1/2) (1/2) (132/1000) = 533/1000 := by decide +kernel
    rw [hm]
    simp only [response,slack,charge,test,mix3,mix,Bool.false_and,Bool.true_and,
      Bool.true_or,Bool.false_or,show indBool false = 0 from rfl,show indBool true = 1 from rfl]
    grind
  · obtain ⟨rfl,rfl,rfl⟩ := hc
    have hm : back.mass (1/2) (1/2) (868/1000) = 467/1000 := by decide +kernel
    rw [hm]
    have hs := dualLink_sum (f true false true) (f true true false) (f true true true)
      (hf (by decide) (by decide) (by decide)) (hf (by decide) (by decide) (by decide))
    simp only [response,slack,charge,test,mix3,mix,Bool.false_and,Bool.true_and,
      Bool.true_or,Bool.false_or,show indBool false = 0 from rfl,show indBool true = 1 from rfl]
    grind

end Shape
end Coordinated
