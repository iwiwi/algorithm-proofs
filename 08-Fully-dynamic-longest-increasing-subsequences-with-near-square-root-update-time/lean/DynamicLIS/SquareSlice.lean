module

public import DynamicLIS.SquarePack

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

variable {b₀ quota age size slots N T : Nat} {live shod : List (Block K)}
  {liveVal copyVal : Value K}

def chunk (ws : List K) (i k : Nat) := (ws.drop i).take k
def sliceArg (p : Value K) (i k : Nat) := Value.pair p (.pair (.nat i) (.nat k))

def sliceBody :=
  let n := blockLen lo.getL
  let raw := blockKeys lo.getL
  let i := hi.getL
  let k := hi.getR
  let next := fun a b => Code.thenDo (.pair lo.getR (.pair a b)) .again
  let skip := next (.diff i n) k
  let len' := Code.diff n i
  let tail := (Code.thenDo (.pair raw i) cutCode).getR
  let done := (Code.thenDo (.pair tail k) cutCode).getL
  let more := Code.thenDo (.pair tail (next .zero (.diff k len'))) appendCode
  Code.branch lo.test (.branch (.le n i) skip (.branch (.le k len') done more)) .zero

def sliceCost (n i k m : Nat) := 180*n+64*min i m+90*k+7

theorem chunk_skip (hs : xs.length≤i) (ys : List K) (k : Nat) :
    chunk (xs++ys) i k=chunk ys (i-xs.length) k := by
  simp only [chunk,List.drop_append,List.drop_eq_nil_of_le hs,List.nil_append]

theorem chunk_end (hs : i<xs.length) (ht : k≤xs.length-i) (ys : List K) :
    chunk (xs++ys) i k=chunk xs i k := by
  rw [chunk,List.drop_append_of_le_length (Nat.le_of_lt hs),
    List.take_append_of_le_length (by rw [List.length_drop];omega)]
  rfl

theorem chunk_more (hs : i<xs.length) (ht : xs.length-i<k) (ys : List K) :
    chunk (xs++ys) i k=xs.drop i ++ chunk ys 0 (k-(xs.length-i)) := by
  rw [chunk,List.drop_append_of_le_length (Nat.le_of_lt hs),List.take_append,
    List.take_of_length_le (by rw [List.length_drop];omega),List.length_drop,
    chunk,List.drop_zero]

theorem slice_body (hslots : Slots W cells p) (hsmall : Small m cells)
    (hw : 0<W) (hi' : i≤W) (hk : k≤W) (hm : m≤W) :
    Runs W sliceBody sliceBody (sliceArg p i k) (letters (chunk (word cells) i k))
      (sliceCost cells.length i k m) := by
  induction hslots generalizing i k with
  | nil =>
    have l' : Runs W sliceBody lo (sliceArg (.nat 0 : Value K) i k) _ 1 := .left
    simp only [word_nil,chunk,List.drop_nil,List.take_nil]
    exact (l'.test_num.miss Runs.zero).weaken (by unfold sliceCost;omega)
  | @cons cell cells c p hc _ ih =>
    have hs := hsmall cell (by simp)
    have rest := (hsmall.sub (List.sublist_cons_self _ _).subset)
    have l' : Runs W sliceBody lo (sliceArg (.pair c p) i k) _ 1 := .left
    have r' : Runs W sliceBody hi (sliceArg (.pair c p) i k) _ 1 := .right
    have raw := hc.raw l'.getL
    have test := l'.test_pair hw
    have skip := raw.getL.le r'.getL hw
    rw [word_cons,List.length_cons]
    by_cases h : cell.word.length≤i
    · rw [chunk_skip h]
      have a' := r'.getL.diff raw.getL h hi'
      have more := (l'.getR.pair (a'.pair r'.getR)).call (ih (i:=i-cell.word.length) rest (by omega) hk)
      exact (test.hit (skip.test_yes h more)).weaken (by unfold sliceCost;omega)
    have h' := Nat.lt_of_not_ge h
    have len' := raw.getL.diff r'.getL (by omega) (by omega)
    have last := r'.getR.le len' hw
    have tail := ((raw.getR.pair r'.getL).seq (cut_run hw hi' _)).getR
    have hi'' : min i m=i := Nat.min_eq_left (by omega)
    by_cases hle : k≤cell.word.length-i
    · rw [chunk_end h' hle]
      have done := ((tail.pair r'.getR).seq (cut_run hw hk _)).getL
      exact (test.hit (skip.test_no h (last.test_yes hle done))).weaken
        (by unfold sliceCost;omega)
    · have hh := Nat.lt_of_not_ge hle
      rw [chunk_more h' hh]
      have d := r'.getR.diff len' (by omega) hk
      have rec' := (l'.getR.pair (Runs.zero.pair d)).call
        (ih (i:=0) (k:=k-(cell.word.length-i)) rest (by omega) (by omega))
      have more := (tail.pair rec').seq (append_run Value.key hw _ _)
      exact (test.hit (skip.test_no h (last.test_no hle more))).weaken
        (by unfold sliceCost;rw [List.length_drop];omega)

end DynamicLIS.Square
