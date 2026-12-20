module

public import DynamicLIS.SquareLists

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

def middleArg (x : Value K) (key : Option K) (ws : List K) (i : Nat) :=
  Value.pair (.pair x (opt key)) (parts ws i)

def separator :=
  let ins := Code.pair lo.getR (.pair hi.getR (.pair lo.getR hi.getR))
  let del := Code.pair hi.getR.getL (.pair hi.getR.getR hi.getR.getR)
  Code.branch (isKey lo.getR) ins del

def separatorOut (A : K) (ws : List K) (key : Option K) (i : Nat) :=
  let u := ws.drop (i+removed key)
  Value.pair (.key A) (.pair (letters u) (letters (key.toList++u)))

theorem separator_ok (hw : 0<W) (hi' : i+removed key≤ws.length) (x : Value K) :
    ∃ A,key.or ws[i]?=some A ∧
      Runs W self separator (middleArg x key ws i) (separatorOut A ws key i) 40 := by
  have l' : Runs W self lo (middleArg x key ws i) _ 1 := .left
  have r' : Runs W self hi (middleArg x key ws i) _ 1 := .right
  cases key with
  | some A =>
    have ins := l'.getR.pair (r'.getR.pair (l'.getR.pair r'.getR))
    exact ⟨A,rfl,((someKey l'.getR hw).hit ins).weaken (by omega)⟩
  | none =>
    have h : i<ws.length := hi'
    have rest := r'.getR
    change Runs W _ _ _ (letters (ws.drop i)) _ at rest
    rw [List.drop_eq_getElem_cons h] at rest
    have del := rest.getL.pair (rest.getR.pair rest.getR)
    exact ⟨ws[i],by rw [List.getElem?_eq_getElem h];rfl,
      ((noKey (i:=0) l'.getR).miss del).weaken (by omega)⟩

def cross :=
  let ctx := Code.pair (.pair lo.getL hi.getL) separator
  let prefix' := Code.thenDo lo (.fix feedBody)
  let trim := Code.thenDo (.pair prefix' hi.getL) trimCode
  let meet := Code.thenDo (.pair trim hi.getR.getL) (.fix feedBody)
  let edit := Code.thenDo (.pair lo.getR hi.getR.getR) appendCode
  Code.thenDo ctx (.pair meet edit)

def crossCost (W n : Nat) := (changeCost W+64)*n+changeCost W+175

theorem cross_ok (hx : MapRep W xs x) (hs : Sorted xs) (hi' : i+removed key≤ws.length)
    (hw : 3*(xs.length+ws.length+1)≤W) :
    ∃ z,Runs W self cross (middleArg x key ws i) (.pair z (letters (fire key i ws)))
      (crossCost W ws.length) ∧ MapRep W (meetAt xs ws key i).val z := by
  obtain ⟨A,ha,split⟩ := separator_ok (self:=self) (by omega : 0<W) hi' x
  have l' : Runs W self lo (middleArg x key ws i) _ 1 := .left
  have r' : Runs W self hi (middleArg x key ws i) _ 1 := .right
  have ctx := (l'.getL.pair r'.getL).pair split
  let e := Value.pair (.pair x (letters (ws.take i))) (separatorOut A ws key i)
  have le : Runs W self lo e _ 1 := .left
  have re : Runs W self hi e _ 1 := .right
  have ht := List.length_take_le i ws
  have hlen : (ws.take i).length+(ws.drop (i+removed key)).length≤ws.length := by
    rw [List.length_drop,List.length_take];omega
  obtain ⟨y,h₁,hy⟩ := feed_ok (self:=self) (ys:=ws.take i) hx hs (by omega)
  have hy' := run_sorted hs (ws.take i)
  have := run_bound hs (ws.take i)
  obtain ⟨u,h₂,hu⟩ := trim_ok (self:=self) hy hy' (by omega) A
  have near := (trim_near (run xs (ws.take i)) A).1
  have hu' := hy'.sublist near.sub
  have := near.sub.length_le
  obtain ⟨z,h₃,hz⟩ := feed_ok (self:=self) (ys:=ws.drop (i+removed key)) hu hu' (by omega)
  have trim := ((le.seq h₁).pair re.getL).seq h₂
  have meet := (trim.pair re.getR.getL).seq h₃
  have edit := (le.getR.pair re.getR.getR).seq (append_run Value.key (by omega) (ws.take i)
    (key.toList++ws.drop (i+removed key)))
  simp only [meetAt,ha,feed_val,fire,List.append_assoc]
  refine ⟨_,(ctx.seq (meet.pair edit)).weaken ?_,hz⟩
  have := Nat.mul_le_mul_left (changeCost W+40) hlen
  simp only [crossCost,replayCost,Nat.add_mul,Nat.mul_add] at this ⊢
  omega

end DynamicLIS.Square
