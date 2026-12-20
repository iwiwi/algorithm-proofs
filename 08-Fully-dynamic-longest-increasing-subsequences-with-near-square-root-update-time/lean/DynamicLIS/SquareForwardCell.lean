module

public import DynamicLIS.SquarePass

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

theorem pass_run (hcell : Cell W cell p) (hb : OK h ys cell)
    (hy : MapRep W ys y) (hx : MapRep W xs x)
    (hu : Sorted ys) (ht : Sorted xs) (hc : Close ys xs)
    (hn : ys.length+cell.word.length<2^h) (hm : xs.length+cell.word.length<2^h)
    (hw : 3*(ys.length+cell.word.length+1)≤W) (hw' : 3*(xs.length+cell.word.length+1)≤W) :
    ∃ q,Runs W self passCode (.pair (.pair y x) p) q (passCost W h) ∧
      Cell W (pass h ys xs cell).val q := by
  have ho : DynamicLIS.Fits h cell.out := by
    rw [hb.out]
    exact ⟨run_sorted hu _,by have := run_bound hu cell.word;omega⟩
  have ha : DynamicLIS.Fits h xs := ⟨ht,by omega⟩
  have hf : DynamicLIS.Fits h ys := ⟨hu,by omega⟩
  have hd := locate_ok hf ha hc
  have hloc := difference_ok (self:=self) hy hx hf ha hc (by omega)
  have budget := pass_bound (W:=W) hb.axis_depth hb.depth
  cases hcell with
  | @mk k z hk hz =>
    let old := stored cell.word k cell.axis cell.tree z
    have l : Runs W self lo (.pair (.pair y x) old) _ 1 := .left
    have arg := (l.getR.pair Runs.right).pair (l.seq hloc)
    simp only [pass]
    split
    · rename_i he
      rw [he] at arg
      have l' : Runs W self lo (.pair (.pair x old) (opt none)) _ 1 := .left
      have r' : Runs W self hi (.pair (.pair x old) (opt none)) _ 1 := .right
      exact ⟨_,(arg.seq ((noKey (i:=0) r').miss l'.getR)).weaken (by omega),.mk hk hz⟩
    · rename_i A he
      rw [he] at arg hd
      have d : Delta ys xs A := hd
      have hcover : cell.word ⊆ cell.axis.keys := by rw [hb.axis_keys];exact hb.cover
      have hv := (repath_ok hb.valid d hcover (h+1)).1
      have hkeys : cell.word ⊆ (repath (h+1) cell.axis xs A cell.tree).val.keys := by
        rw [(repath_shape _ _ _ _ _).keys,hb.keys];exact hb.cover
      have hp := repair_body hx ht hb.valid d hcover (by omega) (by omega) (h+1)
      obtain ⟨z',hz',hmap⟩ := finish_ok (self:=self) hx hk hz hb ha hf ho hc hv hkeys hw (by omega)
      have l' : Runs W self lo (.pair (.pair x old) (.key A)) _ 1 := .left
      have r' : Runs W self hi (.pair (.pair x old) (.key A)) _ 1 := .right
      have ctx := l'.getR.getR.getL.getR.pair l'.getL
      have args := (ctx.pair r').pair l'.getR.getR.getR.getL
      have rekey := (l'.pair (args.seq hp.fix)).seq hz'
      exact ⟨_,(arg.seq ((someKey r' (by omega)).hit rekey)).weaken (by omega),.mk hk hmap⟩

end DynamicLIS.Square
