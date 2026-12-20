module

public import DynamicLIS.SquareGather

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

def stitch :=
  let pair' := Code.pair (root hi.getL) (root hi.getR)
  Code.thenDo (.pair .copy (.thenDo (.pair pair' .zero) spliceCode)) node

def writeArg (A : K) (c : Counts) (v : Bundle K) :=
  Value.pair (.pair (.key A) (chart c)) (rows v)

def writeBody :=
  let call := fun a => Code.thenDo (.pair lo a) .again
  let join' := fun l r => Code.thenDo (.pair hi.getR.getL (.pair l r)) stitch
  let a := lower hi
  let b := upper hi
  let fork := Code.branch (.bin .lessKey lo.getL hi.getR.getL)
    (join' (call a) b) (join' a (call b))
  Code.branch hi.getR.test fork (.thenDo (.pair hi.getR lo.getR) single)

def stitchCost (d : Nat) := chartCost d+91
def writeCost (d h : Nat) := (stitchCost d+96)*h+32

theorem stitch_ok (hw : 0<W) (hl : Sound s ws u') (hr : Sound s ws v') (hm : ws.length≤W)
    (A : K) :
    Runs W self stitch (forked A (rows u') (rows v'))
      (rows (.fork A u' v' (Jumps.combine u'.root v'.root 0).val)) (stitchCost s.depth) := by
  obtain ⟨ha,wa⟩ := brief_mass hl.brief
  obtain ⟨hb,wb⟩ := brief_mass hr.brief
  have h : Runs W self hi (forked A (rows u') (rows v')) _ 1 := .right
  have merge := (((atRoot h.getL).pair (atRoot h.getR)).pair Runs.zero).seq
    (splice_ok hw ha hb (by omega) (by omega))
  exact ((Runs.copy.pair merge).seq (node_ok hw _ _ _ _)).weaken
    (by unfold stitchCost;omega)

theorem write_body (hs : Sound s xs v') (hx : A∈v'.keys) (hc : Encodes s a₁ (start A xs))
    (hm : xs.length+1≤W) :
    Runs W writeBody writeBody (writeArg A a₁ v') (rows (writeLeaf A a₁ v').val)
      (writeCost s.depth v'.depth) := by
  have hw : 0<W := by omega
  induction hs with
  | nil => contradiction
  | @tip B c he =>
    have r' : Runs W writeBody hi (writeArg A a₁ (.tip B c)) _ 1 := .right
    have l' : Runs W writeBody lo (writeArg A a₁ (.tip B c)) _ 1 := .left
    have test : Runs W writeBody hi.getR.test (writeArg A a₁ (.tip B c))
        (.ofBool false) 7 := r'.getR.seq (.atom .isPair (Nat.zero_le _))
    exact (test.miss ((r'.getR.pair l'.getR).seq (single_ok _ _))).weaken
      (by rw [Bundle.depth,writeCost,Nat.mul_zero];omega)
  | @fork B l r c p hl hr he il ir =>
    let e := writeArg A a₁ (.fork B l r c)
    have l' : Runs W writeBody lo e _ 1 := .left
    have r' : Runs W writeBody hi e _ 1 := .right
    have test := r'.getR.test_pair hw
    have branch := l'.getL.lessKey r'.getR.getL hw
    have a' := r'.getR.getR.getL
    have b' := r'.getR.getR.getR
    have h₁ := Nat.mul_le_mul_left (stitchCost s.depth+96) (Nat.le_max_left l.depth r.depth)
    have h₂ := Nat.mul_le_mul_left (stitchCost s.depth+96) (Nat.le_max_right l.depth r.depth)
    rw [Bundle.keys,List.mem_append] at hx
    rw [writeLeaf,writeCost,Bundle.depth,Nat.mul_add,Nat.mul_one]
    split
    · rename_i hh
      have hx' := hx.resolve_right (p.left hh)
      have step := (l'.pair a').call (il hx')
      have st := stitch_ok (self:=writeBody) hw (writeLeaf_ok hl hx' hc).1
        (hr.outside (p.left hh)) hm B
      have next := (r'.getR.getL.pair (step.pair b')).seq st
      exact (test.hit (branch.test_yes hh next)).weaken (by unfold writeCost;omega)
    · rename_i hh
      have hx' := hx.resolve_left (p.right hh)
      have step := (l'.pair b').call (ir hx')
      have st := stitch_ok (self:=writeBody) hw (hl.outside (p.right hh))
        (writeLeaf_ok hr hx' hc).1 hm B
      have next := (r'.getR.getL.pair (a'.pair step)).seq st
      exact (test.hit (branch.test_no hh next)).weaken (by unfold writeCost;omega)

end DynamicLIS.Square
