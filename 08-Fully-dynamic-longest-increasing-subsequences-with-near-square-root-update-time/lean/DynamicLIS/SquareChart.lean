module

public import DynamicLIS.SquareAxis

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

def chart : Counts → Value K
  | .leaf n => .pair (.nat n) (.nat 0)
  | .node n a b => .pair (.nat n) (.pair (chart a) (chart b))

def linkChart := Code.pair (.sum lo.getL hi.getL) .copy
def leaf := Code.pair .copy .zero

theorem atMass (hx : Runs W self f x (chart a₁) t) :
    Runs W self f.getL x (.nat (mass a₁)) (t+3) := by
  cases a₁ <;> exact hx.getL

theorem linkChart_ok (hm : mass a₁+mass a₂≤W) :
    Runs W self linkChart (.pair (chart a₁) (chart a₂) : Value K)
      (chart (pair a₁ a₂)) 18 := by
  have h : Runs W self lo (.pair (chart a₁) (chart a₂) : Value K) _ 1 := .left
  exact (((atMass h).sum (atMass Runs.right) hm).pair Runs.copy)

theorem joinChart (hx : Runs W self f x (chart a₁) t) (hy : Runs W self g x (chart a₂) d)
    (hm : mass a₁+mass a₂≤W) :
    Runs W self (.thenDo (.pair f g) linkChart) x (chart (pair a₁ a₂)) (t+d+23) :=
  ((hx.pair hy).seq (linkChart_ok hm)).weaken (by omega)

def zeroBody :=
  let a := Code.thenDo hi.getL .again
  let b := Code.thenDo hi.getR .again
  Code.branch (Code.test .copy) (.thenDo (.pair a b) linkChart) (.pair .zero .zero)

theorem zero_body (hw : 0<W) (s : STree K) :
    Runs W zeroBody zeroBody (axis s) (chart (zeros s)) (50*s.nodes) := by
  induction s with
  | nil =>
    have h : Runs W zeroBody .copy (axis (.nil : STree K)) (.num 0) 1 := .copy
    exact (h.test_num.miss (Runs.zero.pair Runs.zero)).weaken (by rw [Tree.nodes];decide)
  | tip x t =>
    have h : Runs W zeroBody .copy (.key x) _ 1 := .copy
    have hn : Runs W zeroBody (Code.test .copy) (.key x) (.ofBool false) 4 :=
      h.seq (.atom .isPair (Nat.zero_le _))
    exact (hn.miss (Runs.zero.pair Runs.zero)).weaken (by rw [Tree.nodes];decide)
  | fork x l r t il ir =>
    have h : Runs W zeroBody hi (forked x (axis l) (axis r)) _ 1 := .right
    have j := joinChart (h.getL.call il) (h.getR.call ir) (by simp [zeros_mass])
    exact ((Runs.copy.test_pair hw).hit j).weaken (by rw [Tree.nodes];omega)

def pairArg (a b : Counts) (g : Nat) : Value K :=
  .pair (.pair (chart a) (chart b)) (.nat g)

def spliceBody :=
  let a := lo.getL
  let b := lo.getR
  let x := a.getR.getL
  let y := b.getR.getL
  let next := Code.sum hi x.getL
  let lc' := Code.thenDo (.pair (.pair x y) hi) .again
  let rc' := Code.thenDo (.pair (.pair a.getR.getR b.getR.getR) (.diff next y.getL)) .again
  let fork := Code.branch (.lt next y.getL)
    (.thenDo (.pair lc' b.getR.getR) linkChart)
    (.thenDo (.pair x rc') linkChart)
  Code.branch (.le b.getL (.sum hi a.getL)) a
    (.branch a.getR.test fork (.pair (.diff b.getL hi) .zero))

def spliceCode := Code.fix spliceBody

theorem splice_leaf (hw : 0<W) (ha : k+i≤W) (hb : j≤W) :
    Runs W spliceBody spliceBody (pairArg (.leaf i) (.leaf j) k : Value K)
      (chart (combine (.leaf i) (.leaf j) k).val) 200 := by
  have l' : Runs W spliceBody lo (pairArg (.leaf i) (.leaf j) k : Value K) _ 1 := .left
  have r' : Runs W spliceBody hi (pairArg (.leaf i) (.leaf j) k : Value K) _ 1 := .right
  have test := l'.getR.getL.le (r'.sum l'.getL.getL ha) hw
  simp only [Jumps.combine,Paid.unit]
  by_cases hh : j≤k+i
  · rw [Nat.max_eq_left (by omega : j-k≤i)]
    exact (test.test_yes hh l'.getL).weaken (by omega)
  · rw [Nat.max_eq_right (by omega : i≤j-k)]
    have u' := (l'.getR.getL.diff r' (by omega) hb).pair Runs.zero
    exact (test.test_no hh (l'.getL.getR.test_num.miss u')).weaken (by omega)

end DynamicLIS.Square
