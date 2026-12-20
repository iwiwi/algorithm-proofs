module

public import DynamicLIS.SquareRepath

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

def maxCode := Code.branch (.le lo hi) hi lo

theorem max_ok (hw : 0<W) (i j : Nat) :
    Runs W self maxCode (.pair (.nat i) (.nat j) : Value K) (.nat (max i j)) 11 := by
  have l' : Runs W self lo (.pair (.nat i) (.nat j) : Value K) _ 1 := .left
  have test := l'.le Runs.right hw
  by_cases he : i≤j
  · rw [Nat.max_eq_right he]
    exact test.test_yes he Runs.right
  · rw [Nat.max_eq_left (by omega : j≤i)]
    exact test.test_no he Runs.left

def offsetCode :=
  let query := Code.thenDo (.pair lo.getL lo.getR) ltCount
  Code.branch (isKey lo.getR) (.branch (.bin .lessKey hi lo.getR) .zero query) .zero

theorem offset_ok (hx : MapRep W xs x) (hs : Sorted xs) (hw : 3≤W) (a : Option K) (A : K) :
    Runs W self offsetCode (.pair (.pair x (opt a)) (.key A)) (.nat (offset xs A a))
      (rankCost W+40) := by
  have l' : Runs W self lo (.pair (.pair x (opt a)) (.key A)) _ 1 := .left
  cases a with
  | none => exact ((noKey (i:=0) l'.getR).miss Runs.zero).weaken (by omega)
  | some B =>
    have test := someKey l'.getR (by omega)
    have check := Runs.right.lessKey l'.getR (by omega)
    rw [offset]
    split
    · rename_i he
      have line := (l'.getL.pair l'.getR).seq (rank_lt hx hs hw _)
      exact (test.hit (check.test_no (Std.not_lt.mpr he) line)).weaken (by omega)
    · rename_i he
      exact (test.hit (check.test_yes ((casesLT A B).resolve_right he) Runs.zero)).weaken (by omega)

def evalArg (s : STree K) (x : Value K) (v : Bundle K) :=
  Value.pair (.pair (axis s) x) (rows v)

def evaluate :=
  let direct := Code.thenDo (.pair lo.getL.getR hi) leCount
  let byStart := Code.thenDo (.pair (.pair lo.getL.getR (header lo.getR)) hi) offsetCode
  let jump' := Code.thenDo (.pair (.pair lo.getL.getL (root lo.getR)) hi) (.fix getBody)
  Code.thenDo (.pair direct (.sum byStart jump')) maxCode

def evalCost (W d : Nat) := 2*rankCost W+chartCost d+129

theorem eval_run (hx : MapRep W xs x) (hs : Sorted xs) (hv : Ready s ws xs v')
    (hw : 3≤W) (hm : xs.length+ws.length≤W) (h : Nat) :
    Evaluates W (probe h s xs v') (evalArg s x v') evaluate (evalCost W s.depth) := by
  intro A caller
  have l' : Runs W caller lo (.pair (evalArg s x v') (.key A)) _ 1 := .left
  have first := (l'.getL.getR.pair Runs.right).seq (rank_le hx hs hw A)
  have u' := ((l'.getL.getR.pair (atHeader l'.getR)).pair Runs.right).seq
    (offset_ok hx hs hw _ _)
  have g := get_body hv.normal.align (Nat.le_trans (normal_mass hv.normal hs) hm)
    (by omega) A
  have v'' := ((l'.getL.getL.pair (atRoot l'.getR)).pair Runs.right).seq g.fix
  have hn := Nat.le_trans (normal_bound hv.normal hs A) hm
  rw [←v'.low_eq] at hn
  have both := first.pair (u'.sum v'' hn)
  exact (both.seq (max_ok (by omega) _ _)).weaken (by unfold evalCost chartCost;omega)

end DynamicLIS.Square
