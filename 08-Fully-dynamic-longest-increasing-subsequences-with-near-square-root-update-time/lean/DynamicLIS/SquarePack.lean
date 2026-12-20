module

public import DynamicLIS.SquareEnding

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

def packArg (b k : Nat) (x : Value K) (ws : List K) :=
  Value.pair (.pair (.nat b) (.nat k)) (.pair x (letters ws))

def packBody :=
  let parts := Code.thenDo (.pair hi.getR lo.getL) cutCode
  let start := Code.pair .copy parts
  let build := Code.thenDo (.pair lo.getR.getL hi.getL) make
  let middle := Code.pair lo.getL (.pair build hi.getR)
  let next := Code.pair (.pair lo.getL (.diff lo.getR .one))
    (.pair (outputOf hi.getL) hi.getR)
  let step := start.thenDo (middle.thenDo (.pair hi.getL (.thenDo next .again)))
  Code.branch (.lt .zero lo.getR) step .zero

def packCost (W h b k : Nat) := (makeRate W h*(b+1)+60*b+160)*k+14

theorem pack_body (hx : MapRep W xs x) (hs : Sorted xs) (hb : b₀<2^h)
    (hm : b₀≤W) (hk : k≤W) (hw : 3*(xs.length+ws.length+1)≤W) :
    ∃ p,Runs W packBody packBody (packArg b₀ k x ws) p (packCost W h b₀ k) ∧
      Slots W (pack h b₀ k xs ws).val p := by
  induction k generalizing x xs ws with
  | zero =>
    have l' : Runs W packBody lo (packArg b₀ 0 x ws) _ 1 := .left
    have test := Runs.zero.lt l'.getR (by omega)
    exact ⟨_,(test.test_no (by omega) Runs.zero).weaken (by unfold packCost;omega),.nil⟩
  | succ k ih =>
    have h₀ := List.length_take_le b₀ ws
    have h₁ : (ws.take b₀).length+(ws.drop b₀).length=ws.length := by
      rw [List.length_take,List.length_drop];omega
    obtain ⟨p,build,cell⟩ := make_ok (ws:=ws.take b₀) (self:=packBody)
      hx hs (by omega : (ws.take b₀).length<2^h) (by omega)
    let ctx := packArg b₀ (k+1) x ws
    have l' : Runs W packBody lo ctx _ 1 := .left
    have r' : Runs W packBody hi ctx _ 1 := .right
    have test := Runs.zero.lt l'.getR (by omega)
    have parts' := (r'.getR.pair l'.getL).seq (cut_run (by omega) hm _)
    have start := Runs.copy.pair parts'
    let first := Value.pair ctx (parts ws b₀)
    have l₁ : Runs W packBody lo first _ 1 := .left
    have r₁ : Runs W packBody hi first _ 1 := .right
    have mk := (l₁.getR.getL.pair r₁.getL).seq build
    have middle := l₁.getL.pair (mk.pair r₁.getR)
    let second := packArg b₀ (k+1) p (ws.drop b₀)
    have l₂ : Runs W packBody lo second _ 1 := .left
    have r₂ : Runs W packBody hi second _ 1 := .right
    obtain ⟨y,hy,hy'⟩ := cell.out r₂.getL
    rw [makeBlock_out] at hy'
    have := run_bound hs (ws.take b₀)
    obtain ⟨z,hz,slots⟩ := ih (ws:=ws.drop b₀) hy' (run_sorted hs _) (by omega) (by omega)
    rw [←makeBlock_out h] at slots
    have idx := l₂.getL.pair (l₂.getR.diff (Runs.one (by omega)) (by omega) hk)
    have next := (idx.pair (hy.pair r₂.getR)).call hz
    have loop := start.seq (middle.seq (r₂.getL.pair next))
    have fee := Nat.mul_le_mul_left (makeRate W h) (Nat.add_le_add_right h₀ 1)
    exact ⟨_,(test.test_yes (by omega) loop).weaken
      (by unfold packCost;rw [Nat.mul_succ _ k];omega),.cons cell slots⟩

def seedCode :=
  let args := Code.pair (.pair lo lo) (.pair empty hi)
  Code.thenDo args (.fix packBody)

theorem seed_ok (hb : b₀<2^h) (hm : b₀≤W) (hw : 3*(ws.length+1)≤W) :
    ∃ p,Runs W self seedCode (.pair (.nat b₀) (letters ws)) p (packCost W h b₀ b₀+29) ∧
      Slots W (pack h b₀ b₀ [] ws).val p := by
  obtain ⟨p,hp,hn⟩ := pack_body (ws:=ws) (nil W K) .nil hb hm hm (by simpa using hw)
  have l' : Runs W self lo (.pair (.nat b₀) (letters ws)) _ 1 := .left
  have args := (l'.pair l').pair ((empty_ok (M:=(mapTable K).schema)).pair Runs.right)
  exact ⟨_,(args.seq hp.fix).weaken (by omega),hn⟩

end DynamicLIS.Square
