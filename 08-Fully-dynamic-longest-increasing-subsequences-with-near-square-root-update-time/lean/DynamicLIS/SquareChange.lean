module

public import DynamicLIS.SquarePatch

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

def sizeOfKey (f : Code) := inv (isKey f)

theorem removed_ok (hf : Runs W self f x (opt key) t) (hw : 0<W) :
    Runs W self (sizeOfKey f) x (.nat (removed key)) (t+6) := by
  cases key with
  | none => exact invert (noKey (i:=0) hf) hw
  | some A => exact invert (someKey hf hw) hw

def changeBody :=
  let n := blockLen hi.getL
  let key := lo.getR.getL
  let i := lo.getR.getR
  let later := Code.pair (.pair (outputOf hi.getL) (.pair key (.diff i n))) hi.getR
  Code.branch (.le (.sum i (sizeOfKey key)) n)
    patchCode (.pair hi.getL (.thenDo later .again))

def changeCostAll (W h m n : Nat) := localCost W h m+bridgeCost W h n+120*n

theorem local_mono (hm : k≤m) : localCost W h k≤localCost W h m := by
  have := Nat.mul_le_mul_left (changeCost W+64) hm
  have := Nat.mul_le_mul_left (makeRate W h) (Nat.add_le_add_right hm 2)
  unfold localCost crossCost;omega

theorem change_body (hslots : Slots W cells p) (hl : Linked h xs cells)
    (hx : MapRep W xs x) (hs : Sorted xs) (hp : 0<cells.length) (hsmall : Small m cells)
    (hi' : i+removed key≤(word cells).length)
    (hn : xs.length+(word cells).length+1<2^h) (hw : 3*(xs.length+(word cells).length+2)≤W) :
    ∃ z,Runs W changeBody changeBody (changeArg x key i p) z (changeCostAll W h m cells.length) ∧
      Slots W (change h key xs i cells).val z := by
  induction hslots generalizing x xs i with
  | nil => contradiction
  | @cons cell cells p q hb hslots ih =>
    simp only [word_cons,List.length_append] at hi' hn hw
    have l' : Runs W changeBody lo (changeArg x key i (.pair p q)) _ 1 := .left
    have r' : Runs W changeBody hi (changeArg x key i (.pair p q)) _ 1 := .right
    have hlen := (hb.raw r'.getL).getL
    have inc := l'.getR.getR.sum (removed_ok (key:=key) l'.getR.getL (by omega)) (by omega)
    have test := inc.le hlen (by omega)
    rw [change,List.length_cons]
    split
    · rename_i hh
      obtain ⟨z,hz,hn'⟩ := patch_run (self:=changeBody) hb hslots hl.head hl.tail hx hs hh (by omega) (by omega)
      have := local_mono (h:=h) (W:=W) (hsmall cell (by simp))
      exact ⟨_,(test.test_yes hh hz).weaken
        (by unfold changeCostAll bridgeCost forwardCost;rw [Nat.mul_succ (passCost W h+80) cells.length];omega),hn'⟩
    · rename_i hh
      have hr : removed key≤1 := by cases key <;> simp [removed]
      have hp' : 0<cells.length := by
        cases cells with
        | nil => simp at hi';omega
        | cons => simp
      have hs' : Sorted cell.out := by rw [hl.head.out];exact run_sorted hs _
      obtain ⟨y,ho,hy⟩ := hb.out r'.getL
      have := run_bound hs cell.word
      obtain ⟨z,hz,hn'⟩ := ih (i:=i-cell.word.length) hl.tail hy hs' hp'
        (hsmall.sub (List.sublist_cons_self _ _).subset) (by omega)
        (by rw [hl.head.out];omega) (by rw [hl.head.out];omega)
      have k' := l'.getR.getL.pair (l'.getR.getR.diff hlen (by omega) (by omega))
      have later := ((ho.pair k').pair r'.getR).call hz
      exact ⟨_,(test.test_no hh (r'.getL.pair later)).weaken
        (by unfold changeCostAll bridgeCost forwardCost;rw [Nat.mul_succ (passCost W h+80) cells.length];omega),.cons hb hn'⟩

end DynamicLIS.Square
