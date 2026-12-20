module

public import DynamicLIS.SquareTransfer

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.Dual
open Machine

variable {K : Type} {x y z v p q : Value K} {h g : Heap K} {a c : Code}
  {i j k m n W t u b : Nat} {ed : Edit K} {ws xs ys part : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {R S T U : Region K} {D E : Store K}

variable [LT K] [DecidableLT K] {s s' s'' : Phase K} {mode : Mode K}

variable [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [DecidableLE K]

def allowance (b : Nat) := firstCost b+secondCost b+thirdCost b+2*b+10

theorem execute_round (he : Round b i ed ws x y z k part p q)
    (hl : Rep (limit b) D.live x) (hs : Rep (limit b) D.shadow y) (hi : rankOf ed≤limit b) :
    ∃ R S t,t≤allowance b ∧
      Journey (limit b) (.beginEdit D ed) t (finalize (promote R S (ends b i))) ∧
      Rep (limit b) R (primaryOf b (i+1) (ed.apply ws) p) ∧
      Rep (limit b) S (backupOut q (ends b i) b (ed.apply ws)) ∧
      R.heap.used≤D.live.heap.used+allowance b ∧
      S.heap.used≤D.shadow.heap.used+allowance b := by
  have hw : 0<limit b := by have := (limits b).2.1;omega
  have h₀ : Journey (limit b) (.beginEdit D ed) 1
      (.run (.front ed D.live) ((D.shadow.withEdit ed).launch advanceCopy)) :=
    Journey.one rfl ⟨hl.safe,hs.safe,hi⟩
  obtain ⟨F,t₁,h₁,j₁,f,u₁⟩ := (hs.withEdit hw hi).execute (mode:=.front ed D.live)
    ⟨hi,hl.safe⟩ program_ok.2.2.1 he.front
  obtain ⟨L,t₂,h₂,j₂,l,u₂⟩ := (hl.withLength hw hi f.split.1).execute (mode:=.serve F.snd)
    f.split.2.safe program_ok.2.2.2.1 he.serve
  obtain ⟨T,j₃,h,u₃⟩ := l.send f.split.2 hw
  obtain ⟨S,t₄,h₄,j₄,s,u₄⟩ := h.execute (mode:=.extend L.fst (ends b i)) l.split.1.safe
    program_ok.2.2.2.2 he.extend
  have steps := (((h₀.comp j₁).comp j₂).comp j₃).comp j₄
  have hshort := he.short
  change F.heap.used≤D.shadow.heap.used+3+t₁ at u₁
  change L.heap.used≤D.live.heap.used+4+t₂ at u₂
  change T.heap.used=F.heap.used+part.length+3 at u₃
  refine ⟨L.fst,S,_,?_,steps,l.split.1,s,?_,?_⟩
  all_goals simp only [allowance,Region.fst];omega

end DynamicLIS.Square.Dual
