module

public import Coord.Support

/-! # Kernel arithmetic for one evaluation of a price inequality -/
@[expose] public section
namespace Cells
open Polygon SplineCore SplineBridge SplinePotential

/-- Every coefficient has denominator dividing A. Every input probability
is in units of 1/B. The products and the joint probability are in units
of 1/B². The actual coefficient signs are kept by subtraction. -/
def A : Nat := 248911000000000000000
def scale : Nat := A * B * B
def square (x : Nat) : Rat := (x : Rat) / ((B*B : Nat) : Rat)
def scaled (x : Nat) : Rat := (x : Rat) / (scale : Rat)

structure Vec where
  c : Nat
  x : Nat
  y : Nat
  r : Nat
  u : Nat
  deriving Repr

def Vec.eval (z : Vec) (x y r : Nat) : Nat :=
  z.c * B * B + z.x*x*B + z.y*y*B + z.r*r + z.u*x*y

structure Signed where
  left : Vec
  right : Vec
  deriving Repr

def cf (x y : Nat) : Rat := ((x : Rat) - y) / (A : Rat)

def Signed.form (z : Signed) : Form :=
  ⟨cf z.left.c z.right.c,cf z.left.x z.right.x,cf z.left.y z.right.y,
   cf z.left.r z.right.r,cf z.left.u z.right.u⟩

theorem Signed.scale_val (z : Signed) (x y r : Nat) :
    z.form.val (loc x) (loc y) (square r) (loc x * loc y) =
    scaled (z.left.eval x y r) - scaled (z.right.eval x y r) := by
  simp only [form,Form.val,cf,Vec.eval,scaled,scale,loc,square,Rat.natCast_add,Rat.natCast_mul,A,B]; grind

def Signed.valid (z : Signed) (x y r : Nat) : Bool :=
  let u := z.left.eval x y r
  let v := z.right.eval x y r
  v ≤ u && u ≤ v + scale

def Signed.value (z : Signed) (x y r : Nat) : Nat :=
  z.left.eval x y r - z.right.eval x y r

def Signed.potential (z : Signed) (x y r : Nat) :=
  hTree.evalFrac (z.value x y r) scale

theorem Signed.sound {z : Signed} {x y r : Nat} (hz : z.valid x y r = true) :
    let a := z.form.val (loc x) (loc y) (square r) (loc x * loc y)
    unit a ∧ ((z.potential x y r : Nat) : Rat) =
      h a * ((Sh : Rat) * (D : Rat) * (scale : Rat)) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hz
  have hs : 0 < scale := by decide
  have he : z.value x y r ≤ scale := by unfold value; omega
  have hval : z.form.val (loc x) (loc y) (square r) (loc x * loc y) =
      ((z.value x y r : Nat) : Rat)/(scale : Rat) := by
    rw [scale_val, value, SplineCore.rat_natCast_sub hz.1]
    unfold scaled scale A B; grind
  simp only [hval]
  refine ⟨?_, h_evalFrac_mul hs he⟩
  have h1 := Rat.natCast_le_natCast.mpr he
  have h2 := Rat.natCast_le_natCast.mpr (Nat.zero_le (z.value x y r))
  generalize z.value x y r = n at h1 h2 ⊢
  unfold scale A B at *
  exact ⟨by grind,by grind⟩

structure Raw where
  low : Signed
  high : Signed
  fee : Signed
  deriving Repr

def Raw.test (a : Raw) : Test := ⟨a.low.form,a.high.form,a.fee.form⟩

def Raw.check (a : Raw) (x y r c d : Nat) : Bool :=
  a.low.valid x y r && a.high.valid x y r &&
  (a.fee.right.eval x y r * Sh * D + (c+d) * Sh * D * (scale / 1000000000) ≤
   a.fee.left.eval x y r * Sh * D + a.low.potential x y r + a.high.potential x y r)

private theorem unscale_corner {L R c d P Q : Nat} {v w : Rat}
    (hv : (P : Rat) = v * ((Sh : Rat) * (D : Rat) * (scale : Rat)))
    (hw : (Q : Rat) = w * ((Sh : Rat) * (D : Rat) * (scale : Rat)))
    (hi : R * Sh * D + (c+d) * Sh * D * (scale / 1000000000) ≤ L * Sh * D + P + Q) :
    cost c + cost d ≤ scaled L - scaled R + v + w := by
  have h := Rat.natCast_le_natCast.mpr hi
  simp only [Rat.natCast_mul,Rat.natCast_add,hv,hw] at h
  have fixed : ((scale / 1000000000 : Nat) : Rat) = (scale : Rat)/1000000000 := by decide +kernel
  rw [fixed] at h
  unfold cost scaled; unfold Sh D at h; unfold scale A B at h ⊢; grind

theorem Raw.check_sound {a : Raw} {x y r c d : Nat} (h : a.check x y r c d = true) :
    a.test.ok (loc x) (loc y) (square r) (loc x * loc y) (cost c + cost d) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hl := Signed.sound h.1.1
  have hr := Signed.sound h.1.2
  refine ⟨hl.1,hr.1, ?_⟩
  change _ ≤ a.fee.form.val _ _ _ _ + _ + _
  rw [Signed.scale_val]
  exact unscale_corner hl.2 hr.2 h.2

def cuts (a : Raw) (b : Bool) (x y c d : Nat) : Bool :=
  a.check x y (x*y) c d && a.check x y ((if b then x else y)*B) c d

theorem cuts_sound {a : Raw} {b : Bool} {x y c d : Nat} (h : cuts a b x y c d = true) :
    a.test.ok (loc x) (loc y) (loc x*loc y) (loc x*loc y) (cost c+cost d) ∧
    a.test.ok (loc x) (loc y) (ceiling b (loc x) (loc y)) (loc x*loc y) (cost c+cost d) := by
  simp only [cuts,Bool.and_eq_true] at h
  have e : square (x*y) = loc x*loc y := by simp only [square,loc,Rat.natCast_mul,B]; grind
  have f : square ((if b then x else y)*B) = ceiling b (loc x) (loc y) := by
    cases b <;> simp only [square,loc,ceiling,Bool.false_eq_true,↓reduceIte,Rat.natCast_mul,B] <;> grind
  have h1 := Raw.check_sound h.1
  have h2 := Raw.check_sound h.2
  rw [e] at h1; rw [f] at h2
  exact ⟨h1,h2⟩

end Cells
