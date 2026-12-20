module

public import DynamicLIS.SquareForwardCell
public import DynamicLIS.Initialize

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

inductive Slots (W : Nat) : List (Block K) → Value K → Prop where
  | nil : Slots W [] (.nat 0)
  | cons {cell : Block K} {cells : List (Block K)} {p q : Value K} : Cell W cell p → Slots W cells q → Slots W (cell::cells) (.pair p q)

def forwardArg (x y p : Value K) := Value.pair (.pair x y) p

def forwardBody :=
  let update := Code.thenDo (.pair lo hi.getL) passCode
  let next := Code.pair (.pair (outputOf hi.getL) (outputOf lo)) hi.getR
  let step := Code.thenDo (.pair update hi) (.pair lo (.thenDo next .again))
  Code.branch hi.test step .zero

def forwardCost (W h m : Nat) := (passCost W h+80)*m+7

theorem forward_body (hslots : Slots W cells p) (hl : Linked h xs cells)
    (hx : MapRep W xs x) (hy : MapRep W ys y) (hs : Sorted xs) (ht : Sorted ys)
    (hc : Close xs ys)
    (hn : xs.length+(word cells).length<2^h) (hm : ys.length+(word cells).length<2^h)
    (hw : 3*(xs.length+(word cells).length+1)≤W)
    (hw' : 3*(ys.length+(word cells).length+1)≤W) :
    ∃ q,Runs W forwardBody forwardBody (forwardArg x y p) q (forwardCost W h cells.length) ∧
      Slots W (forward h xs ys cells).val q := by
  induction hslots generalizing xs ys x y with
  | nil =>
    exact ⟨_,(Runs.right.test_num.miss Runs.zero).weaken (by simp [forwardCost]),.nil⟩
  | @cons cell cells p q hcell hslots ih =>
    simp only [word_cons,List.length_append] at hw hw' hn hm
    have hb := hl.head
    obtain ⟨p',hp,h'⟩ := pass_run (self:=forwardBody) hcell hb hx hy hs ht hc
      (by omega) (by omega) (by omega) (by omega)
    have h₁ := run_bound hs cell.word
    have h₂ := run_bound ht cell.word
    have ho : DynamicLIS.Fits h cell.out := by
      rw [hb.out];exact ⟨run_sorted hs _,by omega⟩
    have hb' := pass_ok hb ⟨hs,by omega⟩ ⟨ht,by omega⟩ ho hc
    have he : (pass h xs ys cell).val.out=run ys cell.word := by rw [hb'.out,pass_word]
    have hc' : Close cell.out (pass h xs ys cell).val.out := by
      rw [hb.out,he];exact hc.run hs ht cell.word
    have hs' : Sorted (pass h xs ys cell).val.out := by rw [he];exact run_sorted ht _
    have r' : Runs W forwardBody hi (forwardArg x y (.pair p q)) _ 1 := .right
    have start := ((Runs.left.pair r'.getL).seq hp).pair r'
    have u' : Runs W forwardBody lo (.pair p' (.pair p q)) _ 1 := .left
    have v' : Runs W forwardBody hi (.pair p' (.pair p q)) _ 1 := .right
    obtain ⟨old,ro,hro⟩ := hcell.out v'.getL
    obtain ⟨new,rn,hrn⟩ := h'.out u'
    obtain ⟨q',hq,hq'⟩ := ih hl.tail hro hrn ho.sorted hs' hc'
      (by rw [hb.out];omega) (by rw [he];omega) (by rw [hb.out];omega) (by rw [he];omega)
    have next := ((ro.pair rn).pair v'.getR).call hq
    exact ⟨_,((r'.test_pair (by omega)).hit (start.seq (u'.pair next))).weaken
      (by unfold forwardCost;rw [List.length_cons,Nat.mul_succ];omega),.cons h' hq'⟩

def bridgeArg (x y z p : Value K) := Value.pair (.pair x y) (.pair z p)

def transport :=
  let first := Code.thenDo (.pair lo hi.getR) (.fix forwardBody)
  Code.thenDo (.pair (.pair lo.getR hi.getL) first) (.fix forwardBody)

def bridgeCost (W h n : Nat) := 2*forwardCost W h n+30

theorem transport_ok (hslots : Slots W cells p) (hl : Linked h xs cells)
    (hx : MapRep W xs x) (hy : MapRep W ys y) (hz : MapRep W zs z)
    (hs : Sorted xs) (ht : Sorted zs) (hc : Near ys xs) (hd : Near ys zs)
    (hn : xs.length+(word cells).length<2^h) (hm : zs.length+(word cells).length<2^h)
    (hw : 3*(xs.length+(word cells).length+1)≤W)
    (hw' : 3*(zs.length+(word cells).length+1)≤W) :
    ∃ q,Runs W self transport (bridgeArg x y z p) q (bridgeCost W h cells.length) ∧
      Slots W (bridge h xs ys zs cells).val q := by
  have hu := hs.sublist hc.sub
  have := hc.sub.length_le
  have hn' : ys.length+(word cells).length<2^h := by omega
  obtain ⟨q,hq,hq'⟩ := forward_body hslots hl hx hy hs hu (.inr hc) hn hn' hw (by omega)
  have hl' := (forward_spec hl (.inr hc) hs hu hn hn').1
  obtain ⟨q',hp,hp'⟩ := forward_body hq' hl' hy hz hu ht (.inl hd)
    (by rw [forward_word];omega) (by rw [forward_word];omega)
    (by rw [forward_word];omega) (by rw [forward_word];omega)
  rw [forward_count] at hp
  have l' : Runs W self lo (bridgeArg x y z p) _ 1 := .left
  have r' : Runs W self hi (bridgeArg x y z p) _ 1 := .right
  have first := (l'.pair r'.getR).seq hq.fix
  exact ⟨_,(((l'.getR.pair r'.getL).pair first).seq hp.fix).weaken (by unfold bridgeCost;omega),hp'⟩

end DynamicLIS.Square
