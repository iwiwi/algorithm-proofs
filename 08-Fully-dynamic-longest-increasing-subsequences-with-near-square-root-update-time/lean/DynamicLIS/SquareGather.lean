module

public import DynamicLIS.SquareBundle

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

def gatherArg (o : Counts) (q : Value K) (v : Bundle K) :=
  Value.pair (.pair (chart o) q) (rows v)

def gatherBody (cmp : Code) :=
  let probe := fun a => Code.thenDo (.pair lo.getR a) cmp
  let terminal := Code.branch (isKey hi.getR)
    (.branch (probe hi.getR) lo.getL (root hi)) lo.getL
  let call := fun a => Code.thenDo (.pair lo a) .again
  let partial' := Code.thenDo (.pair (.pair (call (lower hi)) (root (upper hi))) .zero)
    spliceCode
  Code.branch hi.getR.test
    (.branch (probe hi.getR.getL) (call (upper hi)) partial') terminal

def scanCost (d h : Nat) := (chartCost d+114)*h+52

variable {P : Cut K}

theorem gather_body (hw : 0<W) (ht : Test W P q cmp 8)
    (hz : Encodes s o []) (hs : Sound s ws v') (hm : ws.length≤W) :
    Runs W (gatherBody cmp) (gatherBody cmp) (gatherArg o q v')
      (chart (gather o P v').val) (scanCost s.depth v'.depth) := by
  induction hs with
  | @nil c he =>
    have r' : Runs W (gatherBody cmp) hi (gatherArg o q (.nil c)) _ 1 := .right
    have l' : Runs W (gatherBody cmp) lo (gatherArg o q (.nil c)) _ 1 := .left
    exact (r'.getR.test_num.miss ((noKey (i:=0) r'.getR).miss l'.getL)).weaken
      (by rw [Bundle.depth,scanCost,Nat.mul_zero];omega)
  | @tip A c he =>
    have r' : Runs W (gatherBody cmp) hi (gatherArg o q (.tip A c)) _ 1 := .right
    have l' : Runs W (gatherBody cmp) lo (gatherArg o q (.tip A c)) _ 1 := .left
    have test : Runs W (gatherBody cmp) hi.getR.test (gatherArg o q (.tip A c))
        (.ofBool false) 7 := r'.getR.seq (.atom .isPair (Nat.zero_le _))
    have hkey := someKey r'.getR hw
    have branch := (l'.getR.pair r'.getR).seq (ht (a:=A))
    rw [gather,Bundle.depth,scanCost,Nat.mul_zero]
    split
    · rename_i he
      rw [he] at branch
      exact (test.miss (hkey.hit (branch.hit l'.getL))).weaken (by omega)
    · rename_i he
      rw [Bool.eq_false_iff.mpr he] at branch
      exact (test.miss (hkey.hit (branch.miss (atRoot r')))).weaken (by omega)
  | @fork A l r c p hl hr he il ir =>
    let e := gatherArg o q (.fork A l r c)
    have l' : Runs W (gatherBody cmp) lo e _ 1 := .left
    have r' : Runs W (gatherBody cmp) hi e _ 1 := .right
    have test := r'.getR.test_pair hw
    have branch := (l'.getR.pair r'.getR.getL).seq (ht (a:=A))
    have go := (l'.pair r'.getR.getR.getR).call ir
    have call := (l'.pair r'.getR.getR.getL).call il
    obtain ⟨ha,wa⟩ := brief_mass (gather_ok hz hl P).1
    obtain ⟨hb,wb⟩ := brief_mass hr.brief
    have sp := splice_ok (self:=gatherBody cmp) hw ha hb (by omega) (by omega)
    have join' := ((call.pair (atRoot r'.getR.getR.getR)).pair Runs.zero).seq sp
    have h₁ := Nat.mul_le_mul_left (chartCost s.depth+114) (Nat.le_max_left l.depth r.depth)
    have h₂ := Nat.mul_le_mul_left (chartCost s.depth+114) (Nat.le_max_right l.depth r.depth)
    unfold scanCost at go join' ⊢
    rw [gather,Bundle.depth,Nat.mul_add,Nat.mul_one]
    split
    · rename_i he
      rw [he] at branch
      exact (test.hit (branch.hit go)).weaken (by omega)
    · rename_i he
      rw [Bool.eq_false_iff.mpr he] at branch
      exact (test.hit (branch.miss join')).weaken (by omega)

end DynamicLIS.Square
