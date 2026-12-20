module

public import DynamicLIS.SquareCombine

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

def position (s : STree K) (c : Counts) := Value.pair (axis s) (chart c)
def bumpArg (s : STree K) (c : Counts) (A : K) (k : Nat) :=
  Value.pair (position s c) (.pair (.key A) (.nat k))

def jump (a b : Code) := Code.thenDo (.pair (.pair a b) hi) .again

def bumpBody :=
  let branches := lo.getL.getR
  let counts := lo.getR.getR
  let l := branches.getL
  let r := branches.getR
  let a := counts.getL
  let b := counts.getR
  let left := Code.thenDo (.pair (jump l a) b) linkChart
  let right := Code.thenDo (.pair a (jump r b)) linkChart
  Code.branch lo.getL.test
    (.branch (.bin .lessKey hi.getL lo.getL.getL) left right)
    (.pair (.sum lo.getR.getL hi.getR) .zero)

def bumpCode := Code.fix bumpBody

theorem bump_body (ha : Aligned s a₁) (hx : A∈s.keys) (hm : mass a₁+k≤W) (hw : 0<W) :
    Runs W bumpBody bumpBody (bumpArg s a₁ A k) (chart (bump A k s a₁).val)
      (200*(s.depth+1)) := by
  induction ha with
  | nil => contradiction
  | @tip B v n =>
    let e := bumpArg (.tip B v) (.leaf n) A k
    have l' : Runs W bumpBody lo e _ 1 := .left
    have r' : Runs W bumpBody hi e _ 1 := .right
    have test : Runs W bumpBody lo.getL.test e (.ofBool false) 7 :=
      l'.getL.seq (.atom .isPair (Nat.zero_le _))
    exact (test.miss ((l'.getR.getL.sum r'.getR hm).pair Runs.zero)).weaken
      (by rw [Tree.depth];omega)
  | @fork B l r v a b p ha hb il ir =>
    let e := bumpArg (.fork B l r v) (pair a b) A k
    have l' : Runs W bumpBody lo e _ 1 := .left
    have r' : Runs W bumpBody hi e _ 1 := .right
    have test := l'.getL.test_pair hw
    have branch := r'.getL.lessKey l'.getL.getL hw
    have branches := l'.getL.getR
    have counts := l'.getR.getR
    rw [Tree.keys,List.mem_append] at hx
    rw [mass_pair] at hm
    rw [Tree.depth,pair,bump]
    split
    · rename_i he
      have hx' := hx.resolve_right (p.left he)
      have sub := ((branches.getL.pair counts.getL).pair r').call (il hx' (by omega))
      have line := joinChart sub counts.getR (by rw [(bump_ok k ha hx').total];omega)
      exact (test.hit (branch.test_yes he line)).weaken (by omega)
    · rename_i he
      have hx' := hx.resolve_left (p.right he)
      have sub := ((branches.getR.pair counts.getR).pair r').call (ir hx' (by omega))
      have line := joinChart counts.getL sub (by rw [(bump_ok k hb hx').total];omega)
      exact (test.hit (branch.test_no he line)).weaken (by omega)

theorem bump_run (ha : Aligned s a₁) (hx : A∈s.keys) (hm : mass a₁+k≤W) (hw : 0<W) :
    Runs W self bumpCode (bumpArg s a₁ A k) (chart (bump A k s a₁).val)
      (chartCost s.depth) := (bump_body ha hx hm hw).fix

def getBody :=
  let l := lo.getL.getR.getL
  let r := lo.getL.getR.getR
  let a := lo.getR.getR.getL
  let b := lo.getR.getR.getR
  let fork := Code.branch (.bin .lessKey hi lo.getL.getL) (jump l a)
    (.sum a.getL (jump r b))
  Code.branch lo.getL.test fork
    (.branch (isKey lo.getL) (.branch (.bin .lessKey hi lo.getL) .zero lo.getR.getL) .zero)

theorem get_body (ha : Aligned s a₁) (hm : mass a₁≤W) (hw : 0<W) (A : K) :
    Runs W getBody getBody (.pair (position s a₁) (.key A)) (.nat (atKey s a₁ A))
      (200*(s.depth+1)) := by
  induction ha with
  | nil =>
    have l' : Runs W getBody lo (.pair (position .nil (.leaf 0)) (.key A)) _ 1 := .left
    exact (l'.getL.test_num.miss ((noKey (i:=0) l'.getL).miss Runs.zero)).weaken
      (by rw [Tree.depth];omega)
  | @tip B v n =>
    let e := Value.pair (position (.tip B v) (.leaf n)) (.key A)
    have l' : Runs W getBody lo e _ 1 := .left
    have test : Runs W getBody lo.getL.test e (.ofBool false) 7 :=
      l'.getL.seq (.atom .isPair (Nat.zero_le _))
    have key := someKey l'.getL hw
    have br := Runs.right.lessKey l'.getL hw
    rw [at_tip,Tree.depth]
    split
    · rename_i hh
      exact (test.miss (key.hit (br.test_no (Std.not_lt.mpr hh) l'.getR.getL))).weaken (by omega)
    · rename_i hh
      exact (test.miss (key.hit (br.test_yes ((casesLT A B).resolve_right hh) Runs.zero))).weaken
        (by omega)
  | @fork B l r v a b p ha hb il ir =>
    let e := Value.pair (position (.fork B l r v) (pair a b)) (.key A)
    have l' : Runs W getBody lo e _ 1 := .left
    have r' : Runs W getBody hi e _ 1 := .right
    have test := l'.getL.test_pair hw
    have branch := r'.lessKey l'.getL.getL hw
    have branches := l'.getL.getR
    have counts := l'.getR.getR
    rw [mass_pair] at hm
    rw [at_fork,Tree.depth]
    split
    · rename_i he
      have sub := ((branches.getL.pair counts.getL).pair r').call (il (by omega))
      exact (test.hit (branch.test_yes he sub)).weaken (by omega)
    · rename_i he
      have sub := ((branches.getR.pair counts.getR).pair r').call (ir (by omega))
      have line := (atMass counts.getL).sum sub (by have := hb.le A;omega)
      exact (test.hit (branch.test_no he line)).weaken (by omega)

end DynamicLIS.Square
