module

public import DynamicLIS.SquareEndpoints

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

def updatePrefix (h : Nat) (cs : List (Block K)) (ed : Edit K) :=
  if rankOf ed < (word cs).length then (applyEdit h cs ed).val else cs

structure Front (h m : Nat) (cs : List (Block K)) (ws : List K) (ed : Edit K)
    (out : List (Block K)) : Prop where
  linked : Linked h [] out
  small : Small (m+1) out
  size : out.length=cs.length
  rest : ∃ ys,ed.apply (word cs++ws)=word out++ys ∧ ys.length≤ws.length+1

theorem front_spec (hl : Linked h [] cells) (hs : Small m cells)
    (he : ed.legal n (word cells++ws)) (hn : n+1<2^h) :
    Front h m cells ws ed (updatePrefix h cells ed) := by
  have bound := he.1
  rw [List.length_append] at bound
  rw [updatePrefix]
  split
  · rename_i hi'
    have hp : 0<cells.length := by
      cases cells with
      | nil => simp at hi'
      | cons => simp
    have he' : ed.legal n (word cells) := by
      refine ⟨by omega,?_⟩
      cases ed <;> simp [rankOf,Edit.legal] at hi' he ⊢ <;> omega
    have spec := applyEdit_spec hl hp hs hn he'
    refine ⟨spec.linked,spec.growth.small hs,spec.growth.slots,ws,?_,by omega⟩
    rw [spec.text]
    cases ed <;> simp only [rankOf] at hi' <;>
      simp only [Edit.apply,List.take_append_of_le_length (Nat.le_of_lt hi'),
        List.drop_append_of_le_length (Nat.le_of_lt hi'),List.drop_append_of_le_length hi',
        List.append_assoc,List.cons_append]
  · rename_i hi'
    refine ⟨hl,hs.mono (by omega),rfl,?_⟩
    cases ed with
    | insert i A =>
      have h : (word cells).length≤i := Nat.le_of_not_lt hi'
      refine ⟨(Edit.insert (i-(word cells).length) A).apply ws,?_,?_⟩
      · simp [Edit.apply,List.take_append,List.drop_append,List.take_of_length_le h,
          List.drop_eq_nil_of_le h,List.append_assoc]
      · simp [Edit.apply];omega
    | delete i =>
      have h : (word cells).length≤i := Nat.le_of_not_lt hi'
      refine ⟨(Edit.delete (i-(word cells).length)).apply ws,?_,?_⟩
      · simp [Edit.apply,List.take_append,List.drop_append,List.take_of_length_le h,
          List.drop_eq_nil_of_le (show (word cells).length≤i+1 by omega),List.append_assoc,
          show i+1-(word cells).length=i-(word cells).length+1 by omega]
      · simp [Edit.apply];omega
    | substitute i A =>
      have h : (word cells).length≤i := Nat.le_of_not_lt hi'
      refine ⟨(Edit.substitute (i-(word cells).length) A).apply ws,?_,?_⟩
      · simp [Edit.apply,List.take_append,List.drop_append,List.take_of_length_le h,
          List.drop_eq_nil_of_le (show (word cells).length≤i+1 by omega),List.append_assoc,
          show i+1-(word cells).length=i-(word cells).length+1 by omega]
      · simp [Edit.apply];omega

def advanceCopy :=
  let first := Code.branch (.lt lo.getR.getL (.thenDo hi (.fix massBody))) editCode hi
  first.thenDo (.pair (.fix massBody) .copy)

def frontCost (W h m l : Nat) := editCost W h m l+48*l+48

theorem front_run (hs : Slots W cells p) (hl : Linked h [] cells) (hm : Small m cells)
    (he : ed.legal n (word cells++ws)) (hn : n+1<2^h) (hw : 3*(n+2)≤W) :
    let out := updatePrefix h cells ed
    ∃ q,Runs W self advanceCopy (.pair (editArg ed) p) (.pair (.nat (word out).length) q)
      (frontCost W h m cells.length) ∧ Slots W out q := by
  have bound := he.1
  rw [List.length_append] at bound
  have l' : Runs W self lo (.pair (editArg ed) p) _ 1 := .left
  have r' : Runs W self hi (.pair (editArg ed) p) _ 1 := .right
  have sz := mass_body hs (by omega) (by omega)
  have test := l'.getR.getL.lt (r'.seq sz.fix) (by omega)
  dsimp only [updatePrefix]
  split
  · rename_i hi'
    have hp : 0<cells.length := by
      cases cells with
      | nil => simp at hi'
      | cons => simp
    have he' : ed.legal n (word cells) := by
      refine ⟨by omega,?_⟩
      cases ed <;> simp [rankOf,Edit.legal] at hi' he ⊢ <;> omega
    obtain ⟨q,hq,hq'⟩ := edit_run (self:=self) hs hl hp hm he' hn hw
    have spec := applyEdit_spec hl hp hm hn he'
    have more := mass_body hq' (by omega) (by rw [spec.text];have := Edit.length_le he';omega)
    rw [spec.growth.slots] at more
    exact ⟨_,((test.test_yes hi' hq).seq (more.fix.pair Runs.copy)).weaken
      (by unfold frontCost;omega),hq'⟩
  · rename_i hi'
    exact ⟨_,((test.test_no hi' r').seq (sz.fix.pair Runs.copy)).weaken (by unfold frontCost;omega),hs⟩

end DynamicLIS.Square
