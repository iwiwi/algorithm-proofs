module

public import Coord.SplineBridge

/-!
# Convex verification of local prices

With marginals p, q, joint mass r, and the extra variable u = p*q,
every local test used here has the same form. The two output means
and the booked amount are affine in (p,q,r,u). The slack is therefore
concave in these four variables after bounding the input costs by
affine functions on each axis. Tensor interpolation suffices. We allow
an affine upper endpoint above min p q, provided it passes all the tests.
-/

@[expose] public section

namespace Cells
open SplineCore SplinePotential

def mix (t x y : Rat) : Rat := (1-t)*x+t*y
def unit (p : Rat) : Prop := 0 ≤ p ∧ p ≤ 1

theorem mix_zero (x y : Rat) : mix 0 x y = x := by unfold mix; grind
theorem mix_one (x y : Rat) : mix 1 x y = y := by unfold mix; grind
theorem mix_same (t x : Rat) : mix t x x = x := by unfold mix; grind

theorem mix_between {a b : Rat} (hab : a ≤ b) {t : Rat} (ht : unit t) :
    a ≤ mix t a b ∧ mix t a b ≤ b := by
  have h1 := rat_mul_nonneg ht.1 (show 0 ≤ b-a by grind)
  have h2 := rat_mul_nonneg (show 0 ≤ 1-t by have := ht.2; grind) (show 0 ≤ b-a by grind)
  unfold mix; constructor <;> grind

theorem mix_unit {x y t : Rat} (ht : unit t) (hx : unit x) (hy : unit y) :
    unit (mix t x y) := by
  have hl : 0 ≤ 1-t := by have := ht.2; grind
  have ha := rat_mul_nonneg hl hx.1
  have hb := rat_mul_nonneg ht.1 hy.1
  have hc := rat_mul_nonneg hl (show 0 ≤ 1-x by have := hx.2; grind)
  have hd := rat_mul_nonneg ht.1 (show 0 ≤ 1-y by have := hy.2; grind)
  unfold unit mix; constructor <;> grind

theorem mix_mono {t a b c d : Rat} (ht : unit t) (hac : a ≤ c) (hbd : b ≤ d) :
    mix t a b ≤ mix t c d := by
  have h := Rat.mul_le_mul_of_nonneg_left hac (show 0 ≤ 1-t by have := ht.2; grind)
  have h' := Rat.mul_le_mul_of_nonneg_left hbd ht.1
  unfold mix; grind

theorem mix_repr {a b p : Rat} (ha : a ≤ p) (hb : p ≤ b) :
    ∃ t, unit t ∧ mix t a b = p := by
  by_cases h : a = b
  · exact ⟨0, ⟨by decide, by decide⟩, by rw [mix_zero]; grind⟩
  have hd : 0 < b - a := by grind
  have hl := rat_div_nonneg (show 0 ≤ p-a by grind) hd
  have hu := rat_div_nonneg (show 0 ≤ b-p by grind) hd
  have h1 := Rat.div_mul_cancel (a := p - a) (show b-a ≠ 0 by grind)
  have h2 := Rat.div_mul_cancel (a := b - p) (show b-a ≠ 0 by grind)
  have h3 : (p-a)/(b-a) + (b-p)/(b-a) = 1 := by
    apply rat_mul_right_cancel (show b-a ≠ 0 by grind)
    grind
  exact ⟨(p-a)/(b-a), ⟨hl, by grind⟩, by unfold mix; grind⟩

structure Form where
  c : Rat
  p : Rat
  q : Rat
  r : Rat
  u : Rat
  deriving DecidableEq

def Form.val (f : Form) (p q r u : Rat) : Rat := f.c + f.p*p + f.q*q + f.r*r + f.u*u

theorem Form.aff (f : Form) (p q r u p' q' r' u' t : Rat) :
    f.val (mix t p p') (mix t q q') (mix t r r') (mix t u u') =
    mix t (f.val p q r u) (f.val p' q' r' u') := by
  unfold Form.val mix; grind

structure Test where
  low : Form
  high : Form
  fee : Form
  deriving DecidableEq

def Test.ok (g : Test) (p q r u cost : Rat) : Prop :=
  let w := g.low.val p q r u
  let v := g.high.val p q r u
  unit w ∧ unit v ∧ cost ≤ g.fee.val p q r u + h w + h v

theorem Test.mix_ok {g : Test} {p q r u c p' q' r' u' c' t : Rat}
    (h1 : g.ok p q r u c) (h2 : g.ok p' q' r' u' c') (ht : unit t) :
    g.ok (mix t p p') (mix t q q') (mix t r r') (mix t u u') (mix t c c') := by
  simp only [Test.ok, Form.aff] at *
  obtain ⟨hw,hv,hc⟩ := h1
  obtain ⟨hw',hv',hc'⟩ := h2
  refine ⟨mix_unit ht hw hw', mix_unit ht hv hv', ?_⟩
  have lw := h_concave hw.1 hw.2 hw'.1 hw'.2 ht.1 ht.2
  have lv := h_concave hv.1 hv.2 hv'.1 hv'.2 ht.1 ht.2
  have lm := mix_mono ht hc hc'
  unfold mix at lm ⊢; grind

theorem Test.cheaper {g : Test} {p q r u c c' : Rat} (ho : g.ok p q r u c) (hc : c' ≤ c) :
    g.ok p q r u c' := ⟨ho.1, ho.2.1, Rat.le_trans hc ho.2.2⟩

structure Axis where
  a : Rat
  b : Rat
  l : Rat
  r : Rat

def Axis.x (i : Axis) (t : Rat) := mix t i.a i.b
def Axis.y (i : Axis) (t : Rat) := mix t i.l i.r

def Axis.bounds (i : Axis) (f : Rat → Rat) : Prop :=
  ∀ t, unit t → f (i.x t) ≤ i.y t

theorem Axis.mix_x (i : Axis) (s t u : Rat) :
    mix s (i.x t) (i.x u) = i.x (mix s t u) := by unfold x mix; grind

theorem Axis.mix_y (i : Axis) (s t u : Rat) :
    mix s (i.y t) (i.y u) = i.y (mix s t u) := by unfold y mix; grind

theorem Axis.x0 (i : Axis) : i.x 0 = i.a := mix_zero _ _
theorem Axis.x1 (i : Axis) : i.x 1 = i.b := mix_one _ _
theorem Axis.y0 (i : Axis) : i.y 0 = i.l := mix_zero _ _
theorem Axis.y1 (i : Axis) : i.y 1 = i.r := mix_one _ _

def At (g : Test) (i j : Axis) (s t r : Rat) : Prop :=
  g.ok (i.x s) (j.x t) r (i.x s * j.x t) (i.y s + j.y t)

theorem At.moveX {g : Test} {i j : Axis} {s s' t r r' k : Rat}
    (hl : At g i j s t r) (hr : At g i j s' t r') (hk : unit k) :
    At g i j (mix k s s') t (mix k r r') := by
  have h := Test.mix_ok hl hr hk
  rw [Axis.mix_x, mix_same,
    show mix k (i.x s * j.x t) (i.x s' * j.x t) = mix k (i.x s) (i.x s') * j.x t by unfold mix; grind,
    show mix k (i.y s + j.y t) (i.y s' + j.y t) = mix k (i.y s) (i.y s') + j.y t by unfold mix; grind,
    Axis.mix_x, Axis.mix_y] at h
  exact h

theorem At.moveY {g : Test} {i j : Axis} {s t t' r r' k : Rat}
    (hl : At g i j s t r) (hr : At g i j s t' r') (hk : unit k) :
    At g i j s (mix k t t') (mix k r r') := by
  have h := Test.mix_ok hl hr hk
  rw [mix_same, Axis.mix_x,
    show mix k (i.x s * j.x t) (i.x s * j.x t') = i.x s * mix k (j.x t) (j.x t') by unfold mix; grind,
    show mix k (i.y s + j.y t) (i.y s + j.y t') = i.y s + mix k (j.y t) (j.y t') by unfold mix; grind,
    Axis.mix_x, Axis.mix_y] at h
  exact h

def Corners (g : Test) (i j : Axis) (f : Rat → Rat → Rat) : Prop :=
  g.ok i.a j.a (f i.a j.a) (i.a*j.a) (i.l+j.l) ∧
  g.ok i.a j.b (f i.a j.b) (i.a*j.b) (i.l+j.r) ∧
  g.ok i.b j.a (f i.b j.a) (i.b*j.a) (i.r+j.l) ∧
  g.ok i.b j.b (f i.b j.b) (i.b*j.b) (i.r+j.r)

theorem corners_interp {g : Test} {i j : Axis} {f : Rat → Rat → Rat}
    (hc : Corners g i j f) {s t : Rat} (hs : unit s) (ht : unit t) :
    At g i j s t (mix s (mix t (f i.a j.a) (f i.a j.b)) (mix t (f i.b j.a) (f i.b j.b))) := by
  have at00 : At g i j 0 0 (f i.a j.a) := by simpa only [At, Axis.x0, Axis.y0] using hc.1
  have at01 : At g i j 0 1 (f i.a j.b) := by simpa only [At, Axis.x0, Axis.x1, Axis.y0, Axis.y1] using hc.2.1
  have at10 : At g i j 1 0 (f i.b j.a) := by simpa only [At, Axis.x0, Axis.x1, Axis.y0, Axis.y1] using hc.2.2.1
  have at11 : At g i j 1 1 (f i.b j.b) := by simpa only [At, Axis.x1, Axis.y1] using hc.2.2.2
  have h := (at00.moveY at01 ht).moveX (at10.moveY at11 ht) hs
  rwa [show mix s 0 1 = s by unfold mix; grind, show mix t 0 1 = t by unfold mix; grind] at h

theorem corners_product {g : Test} {i j : Axis} (hc : Corners g i j (· * ·))
    {s t : Rat} (hs : unit s) (ht : unit t) : At g i j s t (i.x s * j.x t) := by
  have h := corners_interp hc hs ht
  have heq : mix s (mix t (i.a * j.a) (i.a * j.b)) (mix t (i.b * j.a) (i.b * j.b)) =
      i.x s * j.x t := by unfold Axis.x mix; grind
  rwa [heq] at h

/-- The actual upper endpoint min p q can be strictly smaller than the chosen
test endpoint. Either p or q is an upper bound throughout a box. Both are
separately affine, so the box need not be split along its diagonal. -/
def ceiling (useX : Bool) (p q : Rat) := if useX then p else q

theorem corners_ceiling {g : Test} {i j : Axis} {b : Bool} (hc : Corners g i j (ceiling b))
    {s t : Rat} (hs : unit s) (ht : unit t) : At g i j s t (ceiling b (i.x s) (j.x t)) := by
  have h := corners_interp hc hs ht
  cases b <;> simp only [ceiling, Bool.false_eq_true, ↓reduceIte, mix_same, Axis.x] at h ⊢ <;> exact h

def Covers (g : Test) (f k : Rat → Rat) (a b c d : Rat) : Prop :=
  ∀ p q r, a ≤ p → p ≤ b → c ≤ q → q ≤ d → p*q ≤ r → r ≤ p → r ≤ q → g.ok p q r (p*q) (f p + k q)

theorem by_corners {g : Test} {i j : Axis} {f k : Rat → Rat}
    (hi : i.bounds f) (hj : j.bounds k) (hp : Corners g i j (· * ·))
    {b : Bool} (hc : Corners g i j (ceiling b)) :
    Covers g f k i.a i.b j.a j.b := by
  intro p q r ha hb hd he hl hu hv
  obtain ⟨s,hs,hs'⟩ := mix_repr ha hb
  obtain ⟨t,ht,ht'⟩ := mix_repr hd he
  change i.x s = p at hs'
  change j.x t = q at ht'
  obtain ⟨z,hz,hz'⟩ := mix_repr hl (show r ≤ ceiling b p q by unfold ceiling; split <;> assumption)
  have low := corners_product hp hs ht
  have high := corners_ceiling hc hs ht
  unfold At at low high
  rw [hs',ht'] at low high
  have h := Test.mix_ok low high hz
  rw [mix_same, mix_same, hz', mix_same, mix_same] at h
  have h1 := hi s hs
  have h2 := hj t ht
  rw [hs'] at h1
  rw [ht'] at h2
  exact Test.cheaper h (by grind)

theorem Covers.splitX {g : Test} {f k : Rat → Rat} {a b c d x : Rat}
    (l : Covers g f k a x c d) (r : Covers g f k x b c d) : Covers g f k a b c d := by
  intro p q z ha hb hc hd hz1 hz2 hz3
  by_cases h : p ≤ x
  · exact l _ _ _ ha h hc hd hz1 hz2 hz3
  · exact r _ _ _ (by grind) hb hc hd hz1 hz2 hz3

theorem Covers.splitY {g : Test} {f k : Rat → Rat} {a b c d x : Rat}
    (l : Covers g f k a b c x) (r : Covers g f k a b x d) : Covers g f k a b c d := by
  intro p q z ha hb hc hd hz1 hz2 hz3
  by_cases h : q ≤ x
  · exact l _ _ _ ha hb hc h hz1 hz2 hz3
  · exact r _ _ _ ha hb (by grind) hd hz1 hz2 hz3

end Cells
