module

public import DynamicLIS.SquareDetect

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square
open Machine Measured

variable {K : Type} {x y z v p q e u l r a b : Value K}
  {i j k m n W t d h H : Nat} {self f g c cmp : Code}
  {xs ys zs ws vs : List K} {A B C : K}

variable [LT K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [DecidableLT K] [DecidableLE K]

open Jumps

variable {s s' l' r' : STree K} {a₁ a₂ a₃ a₄ o : Counts} {u' v' w' : Bundle K}
  {F G B' C' L R U V Y Z : K} {q' p' : Value K}

def forked (A : K) (p q : Value K) := Value.pair (.key A) (.pair p q)
def axis : STree K → Value K
  | .nil => .nat 0
  | .tip A _ => .key A
  | .fork A u v _ => forked A (axis u) (axis v)

def axisBody :=
  let args := Code.pair .copy (.half (len .copy))
  let parts := Code.thenDo args (.pair (Flat.access hi) (splitAt hi .zero))
  let node := Code.pair lo (.pair (.thenDo hi.getL .again) (.thenDo hi.getR .again))
  Code.branch (.lt (len .copy) (.sum .one .one)) (Measured.agg .copy)
    (.thenDo parts node)

def axisRate (W : Nat) := Flat.accessCost W 1+splitCost W 1 0+106
def axisCode := Code.fix axisBody

theorem axis_end {h : Nat} (hs : xs.length<2) :
    (mapTable K).measure xs=axis (blank h xs).val := by
  cases xs with
  | nil => cases h <;> rfl
  | cons x xs =>
    have he : xs=[] := by
      rw [List.length_cons] at hs
      exact List.length_eq_zero_iff.mp (by omega)
    subst xs
    cases h <;> rfl

theorem axis_fork (hx : MapRep W xs x) (hw : 3≤W) (hi' : i<xs.length) (he : i=xs.length/2)
    (hl : ∀ p,MapRep W (xs.take i) p → Runs W axisBody axisBody p (axis l') t)
    (hr : ∀ p,MapRep W (xs.drop i) p → Runs W axisBody axisBody p (axis r') d)
    (hn : 2≤xs.length) :
    Runs W axisBody axisBody x (forked xs[i] (axis l') (axis r')) (t+d+axisRate W) := by
  have h₀ : Runs W axisBody .copy x x 1 := .copy
  have one := Runs.one (K:=K) (self:=axisBody) (x:=x) (by omega : 0<W)
  have n' := hx.size h₀
  have test := n'.lt (one.sum one (by omega)) (by omega)
  have half := n'.half (by have := hx.fits;omega)
  rw [←he] at half
  have eng := engine (K:=K) hw
  obtain ⟨y,z,hs,hy,hz⟩ := eng.split (self:=axisBody) hx i
  have key := eng.access (self:=axisBody) hx hi'
  have a' := (h₀.pair half).seq (key.pair hs)
  have b' : Runs W axisBody hi (.pair (.key xs[i]) (.pair y z)) _ 1 := .right
  have go := Runs.left.pair ((b'.getL.call (hl _ hy)).pair (b'.getR.call (hr _ hz)))
  exact (test.test_no (by omega) (a'.seq go)).weaken (by unfold axisRate;omega)

theorem axis_body (hx : MapRep W xs x) (hw : 3≤W) (hh : xs.length≤2^h) :
    Runs W axisBody axisBody x (axis (blank h xs).val) (axisRate W*(blank h xs).work) := by
  induction h generalizing xs x with
  | zero =>
    have he : xs.length<2 := by simp only [Nat.pow_zero] at hh;omega
    have one := Runs.one (K:=K) (self:=axisBody) (x:=x) (by omega : 0<W)
    have h₀ : Runs W axisBody .copy x x 1 := .copy
    have h₁ := (hx.size h₀).lt (one.sum one (by omega)) (by omega)
    rw [←axis_end he]
    exact (h₁.test_yes he (hx.measure h₀)).weaken (by
      have h' : (blank 0 xs).work=1 := by cases xs <;> rfl
      rw [h',Nat.mul_one];unfold axisRate;omega)
  | succ h ih =>
    by_cases he : xs.length<2
    · have one := Runs.one (K:=K) (self:=axisBody) (x:=x) (by omega : 0<W)
      have h₀ : Runs W axisBody .copy x x 1 := .copy
      have h₁ := (hx.size h₀).lt (one.sum one (by omega)) (by omega)
      rw [←axis_end he]
      exact (h₁.test_yes he (hx.measure h₀)).weaken (by
        rw [blank,ite_eq_left he];cases xs <;> simp only [List.head?,Paid.unit,Nat.mul_one] <;>
          unfold axisRate <;> omega)
    have hmid : xs.length/2<xs.length := by omega
    simp only [blank,ite_eq_right he,List.getElem?_eq_getElem hmid]
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    rw [Nat.pow_succ] at hh
    exact axis_fork hx hw hmid rfl
      (fun _ hy => ih hy (by rw [List.length_take];omega))
      (fun _ hy => ih hy (by rw [List.length_drop];omega)) (by omega)

theorem axis_ok (hx : MapRep W xs x) (hs : DynamicLIS.Fits h xs) (hw : 3≤W) :
    Runs W self axisCode x (axis (blank h xs).val) (axisRate W*(2*xs.length+1)+1) :=
  (axis_body hx hw (Nat.le_of_lt hs.size)).fix.weaken
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (blank_ok hs.sorted (Nat.le_of_lt hs.size)).bound) _)

end DynamicLIS.Square
