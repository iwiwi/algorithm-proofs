module

public import DynamicLIS.SquareChart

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

def chartCost (d : Nat) := 200*(d+1)+1

theorem splice_body (hw : 0<W) (hl : Aligned s a₁) (hr : Aligned s a₂)
    (ha : k+mass a₁≤W) (hb : mass a₂≤W) :
    let v := (Jumps.combine a₁ a₂ k).val
    k+mass v=max (k+mass a₁) (mass a₂) ∧
    Runs W spliceBody spliceBody (pairArg a₁ a₂ k : Value K) (chart v) (200*(s.depth+1)) := by
  induction hl generalizing k a₂ with
  | nil =>
    cases hr
    exact ⟨by simp [Jumps.combine,Paid.unit],splice_leaf hw ha hb⟩
  | @tip A v n =>
    cases hr
    exact ⟨by simp only [Jumps.combine,Paid.unit,mass_leaf];omega,splice_leaf hw ha hb⟩
  | @fork A l r v a c p hl hc il ir =>
    cases hr with
    | @fork _ _ _ _ b d _ hr hd =>
      simp only [mass_pair] at ha hb
      let e := pairArg (pair a c) (pair b d) k (K:=K)
      have l' : Runs W spliceBody lo e _ 1 := .left
      have r' : Runs W spliceBody hi e _ 1 := .right
      have u := l'.getL
      have v' := l'.getR
      have done := v'.getL.le (r'.sum u.getL ha) hw
      have xl := u.getR.getL
      have yl := v'.getR.getL
      have next := r'.sum (atMass xl) (by omega)
      have win := next.lt (atMass yl) hw
      have br := u.getR.test_pair hw
      have eq : Jumps.combine (pair a c) (pair b d) k =
          if mass b + mass d ≤ k + (mass a + mass c) then Paid.unit (pair a c)
          else if k + mass a < mass b then
            (Jumps.combine a b k).map (pair · d)
          else
            (Jumps.combine c d (k + mass a - mass b)).map (pair a ·) := by
        simp only [pair,Jumps.combine]
      rw [eq]
      simp only [mass_pair,Tree.depth]
      split
      · rename_i he
        exact ⟨by simp only [Paid.unit,mass_pair];omega,(done.test_yes he u).weaken (by omega)⟩
      · rename_i he
        split
        · rename_i hh
          obtain ⟨ht,hi'⟩ := il hr (k:=k) (by omega) (by omega)
          have hnew := (xl.pair yl).pair r'
          have x' := joinChart (hnew.call hi') v'.getR.getR (by omega)
          exact ⟨by simp only [Paid.map,mass_pair];omega,
            (done.test_no he (br.hit (win.test_yes hh x'))).weaken (by omega)⟩
        · rename_i hh
          obtain ⟨ht,hi'⟩ := ir hd (k:=k+mass a-mass b) (by omega) (by omega)
          have hnew := (u.getR.getR.pair v'.getR.getR).pair
            (next.diff (atMass yl) (by omega) (by omega))
          have x' := joinChart xl (hnew.call hi') (by omega)
          exact ⟨by simp only [Paid.map,mass_pair];omega,
            (done.test_no he (br.hit (win.test_no hh x'))).weaken (by omega)⟩

theorem splice_ok (hw : 0<W) (hl : Aligned s a₁) (hr : Aligned s a₂)
    (ha : mass a₁≤W) (hb : mass a₂≤W) :
    Runs W self spliceCode (pairArg a₁ a₂ 0 : Value K) (chart (Jumps.combine a₁ a₂ 0).val)
      (chartCost s.depth) :=
  (splice_body hw hl hr (k:=0) (by omega) hb).2.fix

end DynamicLIS.Square
