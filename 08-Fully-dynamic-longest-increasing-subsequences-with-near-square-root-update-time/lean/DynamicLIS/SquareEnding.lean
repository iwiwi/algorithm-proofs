module

public import DynamicLIS.SquareEdit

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

def endBody :=
  Code.branch hi.test (.thenDo (.pair (outputOf hi.getL) hi.getR) .again) lo

theorem end_body (hslots : Slots W cells p) (hl : Linked h xs cells)
    (hx : MapRep W xs x) (hw : 0<W) :
    ∃ y,Runs W endBody endBody (.pair x p) y (32*cells.length+7) ∧ MapRep W (run xs (word cells)) y := by
  induction hslots generalizing x xs with
  | nil =>
    have r' : Runs W endBody hi (.pair x (.nat 0)) _ 1 := .right
    exact ⟨_,r'.test_num.miss Runs.left,hx⟩
  | @cons cell cells p q hc _ ih =>
    have r' : Runs W endBody hi (.pair x (.pair p q)) _ 1 := .right
    obtain ⟨z,hz,hn⟩ := hc.out r'.getL
    obtain ⟨y,hy,hm⟩ := ih hl.tail hn
    rw [word_cons,run_append,←hl.head.out]
    exact ⟨_,((r'.test_pair hw).hit ((hz.pair r'.getR).call hy)).weaken
      (by rw [List.length_cons];omega),hm⟩

def endCode := Code.thenDo (.pair empty .copy) (.fix endBody)
def answer := len endCode

theorem end_ok (hslots : Slots W cells p) (hl : Linked h [] cells) (hw : 0<W) :
    ∃ y,Runs W self endCode p y (32*cells.length+27) ∧ MapRep W (tails (word cells)) y := by
  obtain ⟨y,hy,hn⟩ := end_body hslots hl (nil _ _) hw
  exact ⟨_,((empty_ok.pair Runs.copy).seq hy.fix).weaken (by omega),hn⟩

theorem answer_ok (hslots : Slots W cells p) (hl : Linked h [] cells) (hw : 0<W) :
    Runs W self answer p (.nat (tails (word cells)).length) (32*cells.length+36) := by
  obtain ⟨y,hy,hn⟩ := end_ok (self:=self) hslots hl hw
  exact hn.size hy

def snocBody :=
  let step := Code.thenDo (.pair lo.getR hi) .again
  Code.branch lo.test (.pair lo.getL step) (.pair hi .zero)

theorem snoc_body (hslots : Slots W cells p) (hc : Cell W cell q) (hw : 0<W) :
    ∃ z,Runs W snocBody snocBody (.pair p q) z (26*cells.length+11) ∧
      Slots W (cells++[cell]) z := by
  induction hslots with
  | nil =>
    have l' : Runs W snocBody lo (.pair (.nat 0) q) _ 1 := .left
    exact ⟨_,l'.test_num.miss (Runs.right.pair Runs.zero),.cons hc .nil⟩
  | @cons c cs a b ha _ ih =>
    obtain ⟨y,hy,hs⟩ := ih
    have l' : Runs W snocBody lo (.pair (.pair a b) q) _ 1 := .left
    have more := (l'.getR.pair Runs.right).call hy
    exact ⟨_,((l'.test_pair hw).hit (l'.getL.pair more)).weaken
      (by rw [List.length_cons];omega),.cons ha hs⟩

def attach :=
  let build := Code.thenDo (.pair (.thenDo lo endCode) hi) make
  Code.thenDo (.pair lo build) (.fix snocBody)

def extended (h : Nat) (cs : List (Block K)) (ws : List K) :=
  cs++[(makeBlock h (tails (word cs)) ws).val]

theorem attach_ok (hslots : Slots W cells p) (hl : Linked h [] cells)
    (hn : ws.length<2^h) (hw : 3*((word cells).length+ws.length+1)≤W) :
    ∃ z,Runs W self attach (.pair p (letters ws)) z
      (58*cells.length+makeRate W h*(ws.length+1)+60) ∧ Slots W (extended h cells ws) z := by
  obtain ⟨x,hx,hm⟩ := end_ok (self:=self) hslots hl (by omega)
  obtain ⟨y,hy,hc⟩ := make_ok (self:=self) hm (tails_sorted _) hn
    (by have := tails_bound (word cells);omega)
  obtain ⟨z,hz,hr⟩ := snoc_body hslots hc (by omega)
  have l' : Runs W self lo (.pair p (letters ws)) _ 1 := .left
  have go := ((l'.seq hx).pair Runs.right).seq hy
  exact ⟨_,((l'.pair go).seq hz.fix).weaken (by omega),hr⟩

end DynamicLIS.Square
