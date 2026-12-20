module

public import DynamicLIS.SquareChange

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

def rankOf : Edit K → Nat
  | .insert i _ | .delete i | .substitute i _ => i

def valueOf : Edit K → Option K
  | .insert _ A | .substitute _ A => some A
  | .delete _ => none

def isSub : Edit K → Bool
  | .substitute .. => true
  | _ => false

def editArg (ed : Edit K) :=
  Value.pair (opt (valueOf ed)) (.pair (.nat (rankOf ed)) (.ofBool (isSub ed)))

def changeWith (key : Code) :=
  let pre := Code.pair empty (.pair key lo.getR.getL)
  Code.thenDo (.pair pre hi) (.fix changeBody)

def editCode :=
  let sub := Code.thenDo (.pair lo (changeWith .zero)) (changeWith lo.getL)
  Code.branch lo.getR.getR sub (changeWith lo.getL)

def editCost (W h m n : Nat) := 2*changeCostAll W h m n+92

theorem change_run (hslots : Slots W cells p) (hl : Linked h [] cells)
    (hp : 0<cells.length) (hsmall : Small m cells)
    (hi' : rankOf ed+removed key≤(word cells).length)
    (hn : (word cells).length+1<2^h) (hw : 3*((word cells).length+2)≤W)
    (hk : Runs W self f (.pair (editArg ed) p) (opt key) 4) :
    ∃ z,Runs W self (changeWith f) (.pair (editArg ed) p) z (changeCostAll W h m cells.length+38)
      ∧ Slots W (change h key [] (rankOf ed) cells).val z := by
  obtain ⟨z,hz,hz'⟩ := change_body hslots hl (nil _ _) .nil hp hsmall hi'
    (by simpa using hn) (by simpa using hw)
  have l' : Runs W self lo (.pair (editArg ed) p) _ 1 := .left
  have args := (empty_ok (M:=(mapTable K).schema)).pair (hk.pair l'.getR.getL)
  exact ⟨_,((args.pair Runs.right).seq hz.fix).weaken (by omega),hz'⟩

theorem edit_run (hslots : Slots W cells p) (hl : Linked h [] cells)
    (hp : 0<cells.length) (hsmall : Small m cells)
    (he : ed.legal n (word cells)) (hn : n+1<2^h) (hw : 3*(n+2)≤W) :
    ∃ z,Runs W self editCode (.pair (editArg ed) p) z (editCost W h m cells.length)
      ∧ Slots W (applyEdit h cells ed).val z := by
  have hm := he.1
  have h₀ : (word cells).length+1<2^h := by omega
  have h₁ : 3*((word cells).length+2)≤W := by omega
  have l' : Runs W self lo (.pair (editArg ed) p) _ 1 := .left
  have test : Runs W self lo.getR.getR (.pair (editArg ed) p) (.ofBool (isSub ed)) 7 :=
    l'.getR.getR
  cases ed with
  | insert i A =>
    obtain ⟨z,hz,hz'⟩ := change_run (self:=self) (ed:=.insert i A) (key:=some A)
      hslots hl hp hsmall he.2.1 h₀ h₁ l'.getL
    exact ⟨_,(test.miss hz).weaken (by unfold editCost;omega),hz'⟩
  | delete i =>
    obtain ⟨z,hz,hz'⟩ := change_run (self:=self) (ed:=.delete i) (key:=none)
      hslots hl hp hsmall he.2 h₀ h₁ l'.getL
    exact ⟨_,(test.miss hz).weaken (by unfold editCost;omega),hz'⟩
  | substitute i A =>
    have hi' : i< (word cells).length := he.2
    obtain ⟨z,hz,hz'⟩ := change_run (self:=self) (ed:=.substitute i A) (key:=none)
      hslots hl hp hsmall hi' h₀ h₁ (Runs.zero.weaken (by omega))
    simp only [rankOf] at hz'
    have d := change_spec (h:=h) (t:=[]) (o:=none) (i:=i) hl .nil hp hi' hsmall (by simpa using h₀)
    have slots := d.growth.slots
    have hd := fire_delete_len hi'
    let arg := Value.pair (editArg (.substitute i A)) z
    have r' : Runs W self lo arg _ 1 := .left
    have hpos : rankOf (.substitute i A)+removed (some A)≤
        (word (change h none [] i cells).val).length := by
      rw [d.text];simp only [rankOf,removed,Option.isSome,ite_true];omega
    obtain ⟨q,hq,hq'⟩ := change_run (self:=self) (ed:=.substitute i A) (key:=some A)
      hz' d.linked (by rw [slots];exact hp) (m:=m) (d.growth.small hsmall)
      hpos (by rw [d.text];omega) (by rw [d.text];omega) r'.getL
    rw [slots] at hq
    exact ⟨_,(test.hit ((l'.pair hz).seq hq)).weaken (by unfold editCost;omega),hq'⟩

end DynamicLIS.Square
