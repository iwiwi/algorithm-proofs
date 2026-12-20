module

public import DynamicLIS.SquareCell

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

theorem make_ok (hx : MapRep W xs x) (hs : Sorted xs) (hn : ws.length<2^h)
    (hw : 3*(xs.length+ws.length+1)≤W) :
    ∃ y,Runs W self make (.pair x (letters ws)) y (makeRate W h*(ws.length+1)) ∧
      Cell W (makeBlock h xs ws).val y := by
  let s := (blank h (alphabet ws).val).val
  have hb := alphabet_bound ws
  have hz : BlankOK h (alphabet ws).val (blank h (alphabet ws).val) :=
    blank_ok (alphabet_sorted _) (by omega)
  have he : s.keys=(alphabet ws).val := hz.keys
  have hk : ws⊆s.keys := by rw [he]; exact fun _ ha => alphabet_mem.mpr ha
  have hc : s.keys⊆ws := by rw [he]; exact fun _ ha => alphabet_mem.mp ha
  have hd : s.depth≤h := hz.depth
  have hn' : s.nodes≤2*ws.length+1 := by
    rw [show s.nodes=_ from hz.count]
    have := hz.bound
    omega
  obtain ⟨k,h₁,hk'⟩ := buildIndex_ok (self:=self) hn (by omega : 3*(ws.length+1)≤W)
  have h₂ := compile_ok (self:=self) (by omega : 0<W) hz.static hk (by omega)
  have h₃ := startRows_ok (self:=self) hx hs hz.static hk hc (by omega) (by omega) (h+1)
  obtain ⟨z,h₄,hz'⟩ := feed_ok (self:=self) hx hs hw
  rw [←feed_val] at hz'
  have start : Runs W self hi (.pair x (letters ws)) _ 1 := .right
  have arg := Runs.copy.pair (start.seq h₁)
  let e := Value.pair (.pair x (letters ws)) (.pair k (axis s))
  have l' : Runs W self lo e _ 1 := .left
  have r' : Runs W self hi e _ 1 := .right
  have data' := (l'.getR.seq (letters_len (xs:=ws) (by omega : ws.length≤W)).fix).pair l'.getR
  have src := (r'.getR.pair l'.getR).seq h₂
  have trs := (l'.getL.pair src).seq h₃
  have output := data'.pair (r'.pair (trs.pair (l'.seq h₄)))
  refine ⟨_,(arg.seq output).weaken ?_,.mk hk' hz'⟩
  have h₅ := make_cost (W:=W) hd hn'
  dsimp only [s] at h₅
  omega

end DynamicLIS.Square
