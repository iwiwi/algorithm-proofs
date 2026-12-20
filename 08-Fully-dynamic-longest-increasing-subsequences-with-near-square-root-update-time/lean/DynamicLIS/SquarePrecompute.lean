module

public import DynamicLIS.SquareSweep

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

def source (s : STree K) (xs : List K) :=
  Value.pair (position s (zeros s)) (rows (precompute s xs).val)

def compileStatic :=
  let start := Code.pair (.pair lo (.thenDo lo (.fix zeroBody))) hi
  let args := Code.pair lo (.pair (.thenDo lo (.fix buildBody)) hi)
  start.thenDo (.pair lo (.thenDo args (.fix sweepBody)))

def compileCost (d m n : Nat) := 150*m+sweepCost d d n+34

theorem compile_ok (hw : 0<W) (ha : Static [] s) (hk : xs ⊆ s.keys) (hm : xs.length≤W) :
    Runs W self compileStatic (.pair (axis s) (letters xs)) (source s xs)
      (compileCost s.depth s.nodes xs.length) := by
  have hz := zeros_ok ha
  have hb := blank_sound hz ha
  have hc : xs ⊆ (blankBundle (zeros s) s).keys := by rwa [blank_keys]
  have hr := sweep_body hz hb hc hk hm
  rw [blank_depth] at hr
  have u' : Runs W self lo (.pair (axis s) (letters xs)) _ 1 := .left
  have start' := (u'.pair (u'.seq (zero_body hw s).fix)).pair Runs.right
  have l' : Runs W self lo (.pair (position s (zeros s)) (letters xs)) _ 1 := .left
  have args := l'.pair ((l'.seq (build_body hw s (zeros s)).fix).pair Runs.right)
  exact (start'.seq (l'.pair (args.seq hr.fix))).weaken (by unfold compileCost;omega)

end DynamicLIS.Square
