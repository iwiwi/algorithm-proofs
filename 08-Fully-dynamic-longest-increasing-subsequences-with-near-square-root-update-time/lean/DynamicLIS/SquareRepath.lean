module

public import DynamicLIS.SquareAssemble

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

def repairArg (s : STree K) (x : Value K) (A : K) (v : Bundle K) :=
  Value.pair (.pair (.pair (axis s) x) (.key A)) (rows v)

def repairBody :=
  let step := fun a => Code.thenDo (.pair lo a) .again
  let combine' := fun a b =>
    Code.thenDo (.pair lo.getL (.pair hi.getR.getL (.pair a b))) glueCode
  let a := lower hi
  let b := upper hi
  let fork := Code.branch (.bin .lessKey lo.getR hi.getR.getL)
    (combine' (step a) b) (combine' a (step b))
  Code.branch hi.getR.test fork hi

def repairCost (W d h : Nat) := (glueCost W d+96)*h+10

theorem repair_body (hx : MapRep W xs x) (hs : Sorted xs)
    (hv : Ready s ws ys v') (hd : Delta ys xs A) (hk : ws ⊆ s.keys)
    (hw : 3≤W) (hm : 2*xs.length+ws.length≤W) (H : Nat) :
    Runs W repairBody repairBody (repairArg s x A v') (rows (repath H s xs A v').val)
      (repairCost W s.depth v'.depth) := by
  induction hv with
  | @nil c _ =>
    have r' : Runs W repairBody hi (repairArg s x A (.nil c)) _ 1 := .right
    exact (r'.getR.test_num.miss r').weaken (by rw [Bundle.depth,repairCost,Nat.mul_zero];omega)
  | @tip B c _ =>
    have r' : Runs W repairBody hi (repairArg s x A (.tip B c)) _ 1 := .right
    have test : Runs W repairBody hi.getR.test (repairArg s x A (.tip B c))
        (.ofBool false) 7 := r'.getR.seq (.atom .isPair (Nat.zero_le _))
    exact (test.miss r').weaken (by rw [Bundle.depth,repairCost,Nat.mul_zero];omega)
  | @fork B l r c p hl hr he il ir =>
    let e := repairArg s x A (.fork B l r c)
    have l' : Runs W repairBody lo e _ 1 := .left
    have r' : Runs W repairBody hi e _ 1 := .right
    have test := r'.getR.test_pair (by omega)
    have check := l'.getR.lessKey r'.getR.getL (by omega)
    have al := r'.getR.getR.getL
    have ar := r'.getR.getR.getR
    have h₁ := Nat.mul_le_mul_left (glueCost W s.depth+96) (Nat.le_max_left l.depth r.depth)
    have h₂ := Nat.mul_le_mul_left (glueCost W s.depth+96) (Nat.le_max_right l.depth r.depth)
    rw [repairCost,Bundle.depth,Nat.mul_add,Nat.mul_one,repath]
    split
    · rename_i hh
      have hl' := (repath_ok hl hd hk H).1
      have hr' := hr.shift (hd.above fun a ha => Std.lt_of_lt_of_le hh (p.2 a ha))
      have hp : Pivot B (repath H s xs A l).val.keys r.keys := by
        rwa [(repath_shape _ _ _ _ _).keys]
      have g' := glue_run (self:=repairBody) hx hs hl' hr' hp hk hw hm H
      have b' := (l'.getL.pair (r'.getR.getL.pair (((l'.pair al).call il).pair ar))).seq g'
      exact (test.hit (check.test_yes hh b')).weaken (by unfold repairCost;omega)
    · rename_i hh
      have hl' := hl.shift (hd.below fun a ha =>
        Std.le_trans (Std.le_of_lt (p.1 a ha)) (Std.not_lt.mp hh))
      have hr' := (repath_ok hr hd hk H).1
      have hp : Pivot B l.keys (repath H s xs A r).val.keys := by
        rwa [(repath_shape _ _ _ _ _).keys]
      have g' := glue_run (self:=repairBody) hx hs hl' hr' hp hk hw hm H
      have b' := (l'.getL.pair (r'.getR.getL.pair (al.pair ((l'.pair ar).call ir)))).seq g'
      exact (test.hit (check.test_no hh b')).weaken (by unfold repairCost;omega)

end DynamicLIS.Square
