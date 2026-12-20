module

public import DynamicLIS.SquareLive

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

def backupArg (x : Value K) (last : Bool) (b : Nat) (ws : List K) :=
  Value.pair x (packet last b ws.reverse)

def backupOut (x : Value K) (last : Bool) (b : Nat) (ws : List K) :=
  if last then primaryOf b 0 ws x else x

def backupCode :=
  let data := Code.thenDo hi.getR.getR orderWord
  let more := Code.thenDo (.pair lo data) attach
  let promote := Code.thenDo (.pair (.pair hi.getR.getL .zero) more) cache
  Code.branch hi.getL promote more

def backupCost (W h b : Nat) :=
  26*(2*b)+58*b+makeRate W h*(2*b+1)+32*(b+1)+156

theorem extend_spec (hl : Linked h [] cells) (hn : ws.length<2^h) :
    Linked h [] (extended h cells ws) ∧ word (extended h cells ws)=word cells++ws ∧
    (extended h cells ws).length=cells.length+1 := by
  refine ⟨hl.append (.cons (makeBlock_ok _ hn) .nil),?_,?_⟩
  · simp [extended]
  · simp [extended]

theorem backup_ok (hs : Slots W cells p) (hl : Linked h [] cells)
    (hm : cells.length≤b₀) (hn : ws.length<2^h) (hb : ws.length≤2*b₀)
    (hw : 3*((word cells).length+ws.length+1)≤W) (last : Bool) :
    ∃ q,Runs W self backupCode (backupArg p last b₀ ws)
      (backupOut q last b₀ (word cells++ws)) (backupCost W h b₀) ∧
      Slots W (extended h cells ws) q := by
  obtain ⟨q,hq,hq'⟩ := attach_ok (self:=self) hs hl hn hw
  obtain ⟨hl',he,hsize⟩ := extend_spec hl hn
  have l' : Runs W self lo (backupArg p last b₀ ws) _ 1 := .left
  have r' : Runs W self hi (backupArg p last b₀ ws) _ 1 := .right
  have data' := r'.getR.getR.seq (orderWord_ok (by omega) ws)
  have more := (l'.pair data').seq hq
  have fee := Nat.mul_le_mul_left (makeRate W h) (Nat.add_le_add_right hb 1)
  have test : Runs W self hi.getL (backupArg p last b₀ ws) (.ofBool last) 4 := r'.getL
  cases last with
  | false => exact ⟨_,(test.miss more).weaken (by unfold backupCost;omega),hq'⟩
  | true =>
    have h' := cache_ok (self:=self) hq' hl' (by omega) b₀ 0
    rw [he,hsize] at h'
    have promote := ((r'.getR.getL.pair Runs.zero).pair more).seq h'
    exact ⟨_,(test.hit promote).weaken (by unfold backupCost;omega),hq'⟩

end DynamicLIS.Square
