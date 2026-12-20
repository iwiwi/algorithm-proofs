module

public import DynamicLIS.SquareMeeting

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

def changeArg (x : Value K) (key : Option K) (i : Nat) (p : Value K) :=
  Value.pair (.pair x (.pair (opt key) (.nat i))) p

def crossAt :=
  let part := Code.thenDo (.pair (blockKeys hi.getL) lo.getR.getR) cutCode
  Code.thenDo (.pair (.pair lo.getL lo.getR.getL) part) cross

def patchCode :=
  let first := Code.pair .copy crossAt
  let meet := Code.pair (outputOf lo.getR.getL) hi.getL
  let next := Code.thenDo (.pair lo.getL.getL hi.getR) make
  let middle := Code.pair meet (.pair next lo.getR.getR)
  let last := Code.thenDo (.pair lo (.pair (outputOf hi.getL) hi.getR)) transport
  first.thenDo (middle.thenDo (.pair hi.getL last))

def localCost (W h m : Nat) :=
  60*m+crossCost W m+makeRate W h*(m+2)+200

theorem crossAt_ok (hb : Cell W cell p) (hx : MapRep W xs x) (hs : Sorted xs)
    (hi' : i+removed key≤cell.word.length) (hw : 3*(xs.length+cell.word.length+1)≤W)
    (q : Value K) :
    ∃ z,Runs W self crossAt (changeArg x key i (.pair p q))
      (.pair z (letters (fire key i cell.word))) (60*cell.word.length+crossCost W cell.word.length+64)
      ∧ MapRep W (meetAt xs cell.word key i).val z := by
  obtain ⟨z,hz,hn⟩ := cross_ok (self:=self) hx hs hi' hw
  have l' : Runs W self lo (changeArg x key i (.pair p q)) _ 1 := .left
  have r' : Runs W self hi (changeArg x key i (.pair p q)) _ 1 := .right
  have part := ((hb.raw r'.getL).getR.pair l'.getR.getR).seq (cut_run (by omega) (by omega) _)
  exact ⟨_,(((l'.getL.pair l'.getR.getL).pair part).seq hz).weaken (by omega),hn⟩

theorem patch_run (hb : Cell W cell p) (hr : Slots W cells q)
    (hot : OK h xs cell) (hl : Linked h cell.out cells)
    (hx : MapRep W xs x) (hs : Sorted xs) (hi' : i+removed key≤cell.word.length)
    (hn : xs.length+cell.word.length+(word cells).length+1<2^h)
    (hw : 3*(xs.length+cell.word.length+(word cells).length+2)≤W) :
    ∃ z,Runs W self patchCode (changeArg x key i (.pair p q)) z
      (localCost W h cell.word.length+bridgeCost W h cells.length)
      ∧ Slots W (patch h xs key i cell cells).val z := by
  obtain ⟨u,h₁,hu⟩ := crossAt_ok (self:=self) hb hx hs hi' (by omega) q
  let w := fire key i cell.word
  let a := (makeBlock h xs w).val
  have hg : w.length≤cell.word.length+1 :=
    Nat.le_trans (fire_growth _ _ _) (Nat.add_le_add_left
      (show added key≤1 by cases key <;> simp [added]) _)
  obtain ⟨v,h₂,hv⟩ := make_ok (self:=self) (ws:=w) hx hs (by omega : w.length<2^h) (by omega)
  obtain ⟨h₃,h₄⟩ := meetAt_near hs hi'
  rw [←hot.out] at h₃
  have ha : a.out=run xs w := makeBlock_out _ _ _
  rw [←show a.out=run xs (fire key i cell.word) from ha] at h₄
  have hs' : Sorted cell.out := by rw [hot.out];exact run_sorted hs _
  have ht' : Sorted a.out := by rw [ha];exact run_sorted hs _
  have := run_bound hs cell.word
  have := run_bound hs w
  have start := Runs.copy.pair h₁
  let e := Value.pair (changeArg x key i (.pair p q)) (.pair u (letters w))
  have l' : Runs W self lo e _ 1 := .left
  have r' : Runs W self hi e _ 1 := .right
  obtain ⟨old,r₁,ho⟩ := hb.out l'.getR.getL
  have next := (l'.getL.getL.pair r'.getR).seq h₂
  have middle := (r₁.pair r'.getL).pair (next.pair l'.getR.getR)
  let ctx := Value.pair (.pair old u) (.pair v q)
  have r'' : Runs W self hi ctx _ 1 := .right
  obtain ⟨new,r₂,ha'⟩ := hv.out r''.getL
  obtain ⟨z,go,st⟩ := transport_ok (self:=self) hr hl ho hu ha' hs' ht' h₃ h₄
    (by rw [hot.out];omega) (by rw [ha];omega) (by rw [hot.out];omega) (by rw [ha];omega)
  have last := (Runs.left.pair (r₂.pair r''.getR)).seq go
  have fee := Nat.mul_le_mul_left (makeRate W h) (show w.length+1≤cell.word.length+2 by omega)
  exact ⟨_,(start.seq (middle.seq (r''.getL.pair last))).weaken
    (by unfold localCost;omega),.cons hv st⟩

end DynamicLIS.Square
