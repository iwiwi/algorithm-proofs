module

public import DynamicLIS.SquareRebase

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

def assembleArg (s : STree K) (o : Counts) (x : Value K) (v : Bundle K) (a : STree K) :=
  Value.pair (.pair (.pair (axis s) x) (.pair (chart o) (rows v))) (axis a)

def assembleBody :=
  let call := fun a => Code.thenDo (.pair lo a) .again
  let fork := Code.thenDo (.pair lo.getL
    (.pair hi.getL (.pair (call hi.getR.getL) (call hi.getR.getR)))) glueCode
  let extract := Code.thenDo (.pair (.pair lo.getR.getL hi) lo.getR.getR)
    (.fix (gatherBody before))
  let tip := Code.thenDo (.pair hi extract) single
  let nil' := Code.pair (.pair .zero lo.getR.getL) .zero
  Code.branch hi.test fork (.branch (isKey hi) tip nil')

def assembleCost (W d : Nat) := scanCost d d+glueCost W d+64

theorem assemble_body (hx : MapRep W xs x) (hs : Sorted xs)
    (hz : Encodes s o []) (ha : Static [] s') (hv : Sound s ws v') (hd : v'.depth=s.depth)
    (hk : ws ⊆ v'.keys) (hw' : ws ⊆ s.keys) (hc : s'.keys ⊆ ws)
    (hw : 3≤W) (hm : 2*xs.length+ws.length≤W) (H : Nat) :
    Runs W assembleBody assembleBody (assembleArg s o x v' s')
      (rows (assemble H s o xs v' s').val) (assembleCost W s.depth*s'.nodes) := by
  induction ha with
  | nil =>
    have l' : Runs W assembleBody lo (assembleArg s o x v' .nil) _ 1 := .left
    have r' : Runs W assembleBody hi (assembleArg s o x v' .nil) _ 1 := .right
    have node := (Runs.zero.pair l'.getR.getL).pair Runs.zero
    exact (r'.test_num.miss ((noKey (i:=0) r').miss node)).weaken
      (by rw [Tree.nodes,Nat.mul_one];unfold assembleCost;omega)
  | @tip A t he =>
    let e := assembleArg s o x v' (.tip A t)
    have l' : Runs W assembleBody lo e _ 1 := .left
    have r' : Runs W assembleBody hi e _ 1 := .right
    have test : Runs W assembleBody hi.test e (.ofBool false) 4 :=
      r'.seq (.atom .isPair (Nat.zero_le _))
    have ht : Test W (.lt A) (.key A) before 8 :=
      fun {_ _} => Runs.right.lessKey Runs.left (by omega)
    have hg := gather_body (by omega) ht hz hv (by omega)
    rw [hd] at hg
    have extract := ((l'.getR.getL.pair r').pair l'.getR.getR).seq hg.fix
    have tip := (r'.pair extract).seq (single_ok _ _)
    exact (test.miss ((someKey r' (by omega)).hit tip)).weaken
      (by rw [Tree.nodes,Nat.mul_one];unfold assembleCost;omega)
  | @fork A l r c p hl hr h il ir =>
    rw [Tree.keys,List.append_subset] at hc
    have hl' := (assemble_ok hz hl hv hd hk hw' hc.1 H xs).1
    have hr' := (assemble_ok hz hr hv hd hk hw' hc.2 H xs).1
    have hp : Pivot A (assemble H s o xs v' l).val.keys (assemble H s o xs v' r).val.keys :=
      by rwa [assemble_keys,assemble_keys]
    have g' := glue_run (self:=assembleBody) hx hs hl' hr' hp hw' hw hm H
    let e := assembleArg s o x v' (.fork A l r c)
    have l' : Runs W assembleBody lo e _ 1 := .left
    have r' : Runs W assembleBody hi e _ 1 := .right
    have first := (l'.pair r'.getR.getL).call (il hc.1)
    have next := (l'.pair r'.getR.getR).call (ir hc.2)
    have node := (l'.getL.pair (r'.getL.pair (first.pair next))).seq g'
    exact ((r'.test_pair (by omega)).hit node).weaken
      (by rw [Tree.nodes,Nat.mul_add,Nat.mul_add,Nat.mul_one]
          have hh : glueCost W s.depth+64≤assembleCost W s.depth := by unfold assembleCost;omega
          omega)

def startRows :=
  let data' := Code.pair (.pair hi.getL.getL lo) (.pair hi.getL.getR hi.getR)
  Code.thenDo (.pair data' hi.getL.getL) (.fix assembleBody)

theorem startRows_ok (hx : MapRep W xs x) (hs : Sorted xs) (ha : Static [] s)
    (hk : ws ⊆ s.keys) (hc : s.keys ⊆ ws) (hw : 3≤W) (hm : 2*xs.length+ws.length≤W)
    (H : Nat) :
    Runs W self startRows (.pair x (source s ws))
      (rows (assemble H s (zeros s) xs (precompute s ws).val s).val)
      (assembleCost W s.depth*s.nodes+41) := by
  have h := precompute_ok ha hk
  have hr := assemble_body hx hs (zeros_ok ha) ha h.ok h.depth (h.keys.symm ▸ hk) hk hc hw hm H
  have r' : Runs W self hi (.pair x (source s ws)) _ 1 := .right
  have data' := (r'.getL.getL.pair Runs.left).pair (r'.getL.getR.pair r'.getR)
  exact ((data'.pair r'.getL.getL).seq hr.fix).weaken (by omega)

end DynamicLIS.Square
