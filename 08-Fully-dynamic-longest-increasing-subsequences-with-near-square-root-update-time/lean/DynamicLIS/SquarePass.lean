module

public import DynamicLIS.SquareMake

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

variable {cell other : Block K} {input output : Value K}
  {cells rest : List (Block K)} {ed : Edit K} {key : Option K}

def finish :=
  let old := lo.getR
  let input := lo.getL
  let out := outputOf old
  let k := old.getR.getL.getL
  let probe := Code.pair (.pair old.getR.getL.getR input) hi
  let q := Code.pair (.pair out probe) (.pair input k)
  let edited := Code.thenDo (.pair out (.thenDo q (delta evaluate))) flipKey
  Code.pair old.getL (.pair old.getR.getL (.pair hi edited))

def finishCost (W d : Nat) := deltaCost W (evalCost W d)+flipCost W+135

theorem finish_ok (hx : MapRep W xs x) (hy : MapRep W cell.keys y) (hz : MapRep W cell.out z)
    (hb : OK h ys cell) (ht : DynamicLIS.Fits h xs) (hu : DynamicLIS.Fits h ys)
    (ho : DynamicLIS.Fits h cell.out) (hc : Close ys xs)
    (hv : Ready cell.axis cell.word xs v') (hk : cell.word ⊆ v'.keys)
    (hw : 3*(ys.length+cell.word.length+1)≤W) (hm : xs.length+cell.word.length≤W) :
    let detected := (detect h cell.out xs cell.keys (probe h cell.axis xs v')).val
    let old := stored cell.word y cell.axis cell.tree z
    ∃ z', Runs W self finish (.pair (.pair x old) (rows v'))
      (stored cell.word y cell.axis v' z') (finishCost W cell.axis.depth) ∧
      MapRep W (toggle cell.out detected) z' := by
  have he : Evaluates W (probe h cell.axis xs v') (evalArg cell.axis x v') evaluate
      (evalCost W cell.axis.depth) := eval_run hx ht.sorted hv (by omega) hm h
  have h' : Close cell.out (run xs cell.word) := by
    rw [hb.out]
    exact hc.run hu.sorted ht.sorted _
  have hdet := delta_ok (self:=self) he (by omega) hz hx hy ho ht hb.fit
    (changes_rise h' (hv.rank ht.sorted hk (h+1)))
  have how : 3*(cell.out.length+1)≤W := by
    rw [hb.out]
    have := run_bound hu.sorted cell.word
    omega
  obtain ⟨z',hf,hz'⟩ := flipKey_ok (self:=self) hz ho.sorted how
    (detect h cell.out xs cell.keys (probe h cell.axis xs v')).val
  let old := stored cell.word y cell.axis cell.tree z
  let e := Value.pair (.pair x old) (rows v')
  have l' : Runs W self lo e _ 1 := .left
  have r' : Runs W self hi e _ 1 := .right
  have out := l'.getR.getR.getR.getR
  have probe' := (l'.getR.getR.getL.getR.pair l'.getL).pair r'
  have question := (out.pair probe').pair (l'.getL.pair l'.getR.getR.getL.getL)
  have edited := (out.pair (question.seq hdet)).seq hf
  have line := l'.getR.getL.pair (l'.getR.getR.getL.pair (r'.pair edited))
  exact ⟨_,line.weaken (by unfold finishCost;omega),hz'⟩

def rekey :=
  let old := lo.getR
  let ctx := Code.pair old.getR.getL.getR lo.getL
  let args := Code.pair (.pair ctx hi) old.getR.getR.getL
  Code.thenDo (.pair lo (.thenDo args (.fix repairBody))) finish

def passCode :=
  let arg := Code.pair (.pair lo.getR hi) (.thenDo lo difference)
  Code.thenDo arg (.branch (isKey hi) rekey lo.getR)

def passCost (W h : Nat) :=
  differenceCost W+repairCost W h h+finishCost W h+98

theorem pass_bound (h₁ : d≤h) (h₂ : m≤h) :
    differenceCost W+repairCost W d m+finishCost W d+98≤passCost W h := by
  have hc : chartCost d≤chartCost h := by unfold chartCost;omega
  have he : evalCost W d≤evalCost W h := by unfold evalCost;omega
  have ht := Nat.mul_le_mul_left (3*logFactor W)
    (show rankCost W+evalCost W d+26+120≤rankCost W+evalCost W h+26+120 by omega)
  have hf : finishCost W d≤finishCost W h := by
    unfold finishCost deltaCost findCost countCost;omega
  have hr := Nat.mul_le_mul (show glueCost W d+96≤glueCost W h+96 by
    unfold glueCost shiftCost;omega) h₂
  unfold passCost repairCost;omega

end DynamicLIS.Square
