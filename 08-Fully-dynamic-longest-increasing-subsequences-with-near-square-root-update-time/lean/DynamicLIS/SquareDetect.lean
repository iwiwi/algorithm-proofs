module

public import DynamicLIS.SquareFind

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

def Evaluates (W : Nat) (F : K→Paid Nat) (p : Value K) (f : Code) (t : Nat) :=
  ∀ {A caller}, Runs W caller f (.pair p (.key A)) (.nat (F A).val) t

def compareWith (f : Code) := Code.eq (.thenDo (.pair lo.getL hi) leCount)
  (.thenDo (.pair lo.getR hi) f)

def question (x y z p : Value K) := Value.pair (.pair x p) (.pair y z)

def delta (f : Code) :=
  let probe := fun g => Code.thenDo (.pair g lo) (find (compareWith f))
  let first := fun a b => Code.thenDo (.pair a b) earlier
  first (probe lo.getL) (first (probe hi.getL) (probe hi.getR))

def deltaCost (W t : Nat) := 3*findCost W (rankCost W+t+26)+80

theorem changes_rise {F : K→Paid Nat} (h : Close xs ys)
    (he : ∀ A,(F A).val=rank ys (.le A)) : Rising (changed xs F) := by
  intro i j hij hi'
  simp only [changed,Paid.map,he,decide_eq_true_eq] at hi' ⊢
  rcases h.cases with rfl|⟨a,ha⟩
  · contradiction
  exact (ha.different j).mpr (Std.le_trans ((ha.different i).mp hi') hij)

def pre {F : K→Paid Bool} (hr : Rising F) : Cut K where
  test A := !(F A).val
  down := by
    intro a b hab hb
    simp only [Bool.not_eq_true'] at hb ⊢
    exact Bool.eq_false_iff.mpr (fun h => Bool.eq_false_iff.mp hb (hr (Std.le_of_lt hab) h))

theorem same_test {F : K→Paid Nat} (hf : Evaluates W F p f t) (hx : MapRep W xs x)
    (hs : Sorted xs) (hw : 3≤W) (hr : Rising (changed xs F)) :
    Test W (pre hr) (.pair x p) (compareWith f) (rankCost W+t+26) := by
  intro A caller
  have l' : Runs W caller lo (.pair (.pair x p) (.key A)) _ 1 := .left
  have u' := (l'.getL.pair Runs.right).seq (rank_le hx hs hw A)
  have v' := (l'.getR.pair Runs.right).seq (hf (A:=A))
  have he : (pre hr).test A=decide (rank xs (.le A)=(F A).val) := by
    rw [Bool.eq_iff_iff]
    simp [pre,changed,Paid.map]
  rw [he]
  exact (u'.eq v' (by omega)).weaken (by omega)

theorem delta_ok {F : K→Paid Nat} (hf : Evaluates W F p f t) (hw : 3≤W)
    (hx : MapRep W xs x) (hy : MapRep W ys y) (hz : MapRep W zs z)
    (hs : DynamicLIS.Fits h xs) (ha : DynamicLIS.Fits h ys) (hb : DynamicLIS.Fits h zs)
    (hr : Rising (changed xs F)) :
    Runs W self (delta f) (question x y z p) (opt (detect h xs ys zs F).val) (deltaCost W t) := by
  have ht : Test W (pre hr) (.pair x p) (compareWith f) (rankCost W+t+26) := same_test hf hx hs.sorted hw hr
  have he : ∀ A,¬ (pre hr).test A=true ↔ (changed xs F A).val=true := by
    intro A
    simp only [pre,Bool.not_eq_true',Bool.not_eq_false]
  have l' : Runs W self lo (question x y z p) _ 1 := .left
  have r' : Runs W self hi (question x y z p) _ 1 := .right
  have a' := (l'.getL.pair l').seq (find_ok ht hx hs hw hr he)
  have b' := (r'.getL.pair l').seq (find_ok ht hy ha hw hr he)
  have c' := (r'.getR.pair l').seq (find_ok ht hz hb hw hr he)
  have bc := (b'.pair c').seq (earlier_ok (by omega) _ _)
  exact ((a'.pair bc).seq (earlier_ok (by omega) _ _)).weaken (by unfold deltaCost;omega)

def difference := Code.thenDo (.pair .copy (.pair hi empty)) (delta leCount)
def differenceCost (W : Nat) := deltaCost W (rankCost W)+24

theorem difference_ok (hx : MapRep W xs x) (hy : MapRep W ys y)
    (hs : DynamicLIS.Fits h xs) (ha : DynamicLIS.Fits h ys) (hc : Close xs ys) (hw : 3≤W) :
    Runs W self difference (.pair x y) (opt (locate h xs ys).val) (differenceCost W) := by
  let F := fun a => Paid.unit (rank ys (.le a))
  have hf : Evaluates W F y leCount (rankCost W) := fun {_ _} => rank_le hy ha.sorted hw _
  have a' := delta_ok (self:=self) hf hw hx hy (nil _ _) hs ha (.empty h)
    (changes_rise hc (fun _ => rfl))
  exact ((Runs.copy.pair (Runs.right.pair empty_ok)).seq a').weaken
    (by unfold differenceCost;omega)

end DynamicLIS.Square
