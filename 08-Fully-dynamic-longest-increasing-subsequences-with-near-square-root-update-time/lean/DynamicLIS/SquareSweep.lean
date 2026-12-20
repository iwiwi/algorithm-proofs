module

public import DynamicLIS.SquareWrite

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

def scanArg (s : STree K) (o : Counts) (A : K) (v : Bundle K) :=
  Value.pair (.pair (position s o) (.key A)) (rows v)

def scanStep :=
  let first := Code.thenDo (.pair (.pair lo.getL.getR lo.getR) hi) (.fix (gatherBody atMost))
  let next := Code.thenDo (.pair (.pair lo.getL.getL first) (.pair lo.getR .one)) bumpCode
  Code.thenDo (.pair (.pair lo.getR next) hi) (.fix writeBody)

def scanResult (s : STree K) (o : Counts) (A : K) (v : Bundle K) :=
  let c := (gather o (.le A) v).val
  (writeLeaf A (bump A 1 s c).val v).val

def scanRate (d h : Nat) := scanCost d h+chartCost d+writeCost d h+80

theorem scan_step (hz : Encodes s o []) (hs : Sound s xs v') (hk : xs ⊆ v'.keys)
    (ha : A∈v'.keys) (hb : A∈s.keys) (hm : xs.length+1≤W) :
    Runs W self scanStep (scanArg s o A v') (rows (scanResult s o A v'))
      (scanRate s.depth v'.depth) := by
  have hw : 0<W := by omega
  have hg := gather_body hw (P:=Cut.le A) (q:=.key A) (cmp:=atMost)
    (fun {_ _} => le_cmp hw _ _) hz hs (by omega)
  have hp := gather_profile hz hs hk (.le A)
  have h' := encoded_mass hp
  have hm' := Nat.le_trans (tails_bound (above (.le A) xs)) (List.length_filter_le _ _)
  have he : (profile xs (.le A)).length≤xs.length := hm'
  have hh := bump_run hp.align hb (k:=1) (self:=self) (by omega) hw
  have hc := write_body hs ha (hp.cons hb) hm
  have l' : Runs W self lo (scanArg s o A v') _ 1 := .left
  have first := ((l'.getL.getR.pair l'.getR).pair Runs.right).seq hg.fix
  have next := ((l'.getL.getL.pair first).pair (l'.getR.pair (Runs.one hw))).seq hh
  exact (((l'.getR.pair next).pair Runs.right).seq hc.fix).weaken (by unfold scanRate;omega)

def sweepArg (s : STree K) (o : Counts) (v : Bundle K) (xs : List K) :=
  Value.pair (position s o) (.pair (rows v) (letters xs))

def sweepBody :=
  let next := Code.thenDo (.pair lo (.pair hi.getL hi.getR.getR)) .again
  Code.branch hi.getR.test (.thenDo (.pair (.pair lo hi.getR.getL) next) scanStep) hi.getL

def sweepCost (d h n : Nat) := (scanRate d h+46)*n+14

theorem sweep_body (hz : Encodes s o []) (hs : Sound s [] v') (hk : xs ⊆ v'.keys)
    (ha : xs ⊆ s.keys) (hm : xs.length≤W) :
    Runs W sweepBody sweepBody (sweepArg s o v' xs) (rows (sweep s o v' xs).val)
      (sweepCost s.depth v'.depth xs.length) := by
  induction xs with
  | nil =>
    have r' : Runs W sweepBody hi (sweepArg s o v' []) _ 1 := .right
    exact (r'.getR.test_num.miss r'.getL).weaken (by simp [sweepCost])
  | cons A xs ih =>
    obtain ⟨h₁,h₂⟩ := List.cons_subset.mp hk
    obtain ⟨h₃,h₄⟩ := List.cons_subset.mp ha
    rw [List.length_cons] at hm ⊢
    specialize ih h₂ h₄ (by omega)
    have h' := sweep_shape s o v' xs
    have hs' := (sweep_ok hz hs h₂ h₄).1
    have k' : xs ⊆ (sweep s o v' xs).val.keys := by rwa [h'.keys]
    have a' : A∈(sweep s o v' xs).val.keys := by rwa [h'.keys]
    have step := scan_step (self:=sweepBody) hz hs' k' a' h₃ hm
    rw [h'.depth] at step
    have l' : Runs W sweepBody lo (sweepArg s o v' (A::xs)) _ 1 := .left
    have r' : Runs W sweepBody hi (sweepArg s o v' (A::xs)) _ 1 := .right
    have next := (l'.pair (r'.getL.pair r'.getR.getR)).call ih
    have body := ((l'.pair r'.getR.getL).pair next).seq step
    exact ((r'.getR.test_pair (by omega)).hit body).weaken
      (by unfold sweepCost;rw [Nat.mul_succ];omega)

end DynamicLIS.Square
