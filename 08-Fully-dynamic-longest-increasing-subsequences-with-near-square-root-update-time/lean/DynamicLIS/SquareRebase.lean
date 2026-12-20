module

public import DynamicLIS.SquarePrecompute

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

def headerArg (A : Option K) (a : Counts) := Value.pair (opt A) (chart a)
def rebaseArg (s : STree K) (x : Value K) (a b : Counts) (A B : Option K) :=
  Value.pair (.pair (axis s) x) (.pair (headerArg A a) (headerArg B b))

def shiftCode :=
  let a := hi.getL.getL
  let b := hi.getR.getL
  let left := hi.getL.getR
  let right := hi.getR.getR
  let query := fun c => Code.thenDo (.pair lo.getR c) ltCount
  let gap' := Code.diff (query b) (query a)
  let shifted := Code.thenDo (.pair (.pair lo.getL right) (.pair b gap')) bumpCode
  let both := Code.thenDo (.pair (.pair left shifted) .zero) spliceCode
  Code.branch (isKey a) (.branch (isKey b) both left) right

def shiftCost (W d : Nat) := 2*rankCost W+2*chartCost d+144

theorem shift_ok (hx : MapRep W xs x) (hs : Sorted xs)
    (hl : Normal s ws xs ys a₁) (hr : Normal s ws xs zs a₂)
    (hp : Sep ys zs) (hk : ws ⊆ s.keys) (hw : 3≤W) (hm : 2*xs.length+ws.length≤W)
    (H : Nat) :
    Runs W self shiftCode (rebaseArg s x a₁ a₂ ys.head? zs.head?)
      (chart (rebase H s xs a₁ a₂ ys.head? zs.head?).val)
      (shiftCost W s.depth) := by
  have l' : Runs W self lo (rebaseArg s x a₁ a₂ ys.head? zs.head?) _ 1 := .left
  have r' : Runs W self hi (rebaseArg s x a₁ a₂ ys.head? zs.head?) _ 1 := .right
  have wa := normal_mass hl hs
  have wb := normal_mass hr hs
  cases ys with
  | nil =>
    rw [List.head?_nil,rebase]
    exact ((noKey (i:=0) r'.getL.getL).miss r'.getR.getR).weaken (by unfold shiftCost;omega)
  | cons A ys =>
    have test := someKey r'.getL.getL (by omega)
    cases zs with
    | nil =>
      exact (test.hit ((noKey (i:=0) r'.getR.getL).miss r'.getL.getR)).weaken
        (by unfold shiftCost;omega)
    | cons B zs =>
      have he := hp A (by simp) B (by simp)
      have hv := hk (hr.sub List.mem_cons_self)
      have g' := gap_rank he xs
      have := rank_le_length xs (.lt B)
      have hgap : mass a₂+gap xs A B≤W := by omega
      have hc := bump_run (self:=self) hr.align hv hgap (by omega)
      have hb := bump_ok (gap xs A B) hr.align hv
      have hg := splice_ok (self:=self) (by omega : 0<W) hl.align hb.align
        (by omega) (by rw [hb.total];exact hgap)
      have ra := (l'.getR.pair r'.getL.getL).seq (rank_lt hx hs hw A)
      have rb := (l'.getR.pair r'.getR.getL).seq (rank_lt hx hs hw B)
      have step := rb.diff ra (by omega) (by omega)
      have moved := ((l'.getL.pair r'.getR.getR).pair (r'.getR.getL.pair step)).seq hc
      have both := ((r'.getL.getR.pair moved).pair Runs.zero).seq hg
      exact (test.hit ((someKey r'.getR.getL (by omega)).hit both)).weaken
        (by unfold shiftCost;omega)

def glueArg (s : STree K) (x : Value K) (A : K) (u v : Bundle K) :=
  Value.pair (.pair (axis s) x) (forked A (rows u) (rows v))

def glueCode :=
  let args := Code.pair lo (.pair hi.getR.getL.getL hi.getR.getR.getL)
  Code.thenDo (.pair hi (.thenDo args shiftCode)) node

def glueCost (W d : Nat) := shiftCost W d+80

theorem row_header (v : Bundle K) (hv : Runs W self f x (rows v) t) :
    Runs W self f.getL x (headerArg v.low v.root) (t+3) := by
  cases v <;> exact hv.getL

theorem glue_run (hx : MapRep W xs x) (hs : Sorted xs)
    (hl : Ready s ws xs u') (hr : Ready s ws xs v')
    (hp : Pivot A u'.keys v'.keys) (hk : ws ⊆ s.keys)
    (hw : 3≤W) (hm : 2*xs.length+ws.length≤W) (H : Nat) :
    Runs W self glueCode (glueArg s x A u' v') (rows (glue H s xs A u' v').val)
      (glueCost W s.depth) := by
  have h := shift_ok (self:=self) hx hs hl.normal hr.normal hp.sep hk hw hm H
  rw [←u'.low_eq,←v'.low_eq] at h
  have r' : Runs W self hi (glueArg s x A u' v') _ 1 := .right
  have args := Runs.left.pair ((row_header u' r'.getR.getL).pair (row_header v' r'.getR.getR))
  exact ((r'.pair (args.seq h)).seq (node_ok (by omega) _ _ _ _)).weaken
    (by unfold glueCost;omega)

end DynamicLIS.Square
