module

public import DynamicLIS.SquareRank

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

def inv (f : Code) := Code.branch f .zero .one
def before := Code.bin .lessKey hi lo
def atMost := inv (.op .lessKey)
def ltCount := count before
def leCount := count atMost
def rankCost (W : Nat) := countCost W 8

theorem invert {v : Bool} (hr : Runs W self c p (.ofBool v) t) (hw : 0<W) :
    Runs W self (inv c) p (.ofBool (!v)) (t+3) := by
  cases v
  · exact (hr.miss (Runs.one hw)).weaken (by omega)
  · exact (hr.hit Runs.zero).weaken (by omega)

theorem le_cmp (hw : 0<W) (A B : K) :
    Runs W self atMost (.pair (.key A) (.key B)) (.ofBool (decide (B≤A))) 8 := by
  have h' : Runs W self (.op .lessKey) (.pair (.key A) (.key B))
      (.ofBool (decide (A<B))) 1 := Runs.atom .lessKey (Value.bool_word (K:=K) hw _)
  have he : (!decide (A<B))=decide (B≤A) := by rw [Bool.eq_iff_iff];simp [Std.not_lt]
  rw [←he]
  exact (invert h' hw).weaken (by omega)

theorem rank_lt (hx : MapRep W xs x) (hs : Sorted xs) (hw : 3≤W) (A : K) :
    Runs W self ltCount (.pair x (.key A)) (.nat (rank xs (.lt A))) (rankCost W) := by
  refine count_ok (cmp:=before) (t:=8) ?_ hx hs hw
  intro B caller
  exact Runs.right.lessKey Runs.left (by omega)

theorem rank_le (hx : MapRep W xs x) (hs : Sorted xs) (hw : 3≤W) (A : K) :
    Runs W self leCount (.pair x (.key A)) (.nat (rank xs (.le A))) (rankCost W) :=
  count_ok (cmp:=atMost) (t:=8) (fun {_ _} => le_cmp (by omega) _ _) hx hs hw

theorem cut_eq (hs : Sorted xs) (p : Cut K) :
    xs.take (rank xs p)=xs.filter p.test ∧ xs.drop (rank xs p)=above p xs := by
  induction xs with
  | nil => simp [above]
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hl,hr⟩ := ih hs
    rw [rank_cons,List.filter_cons,above_cons]
    split
    · exact ⟨by simp [hl],by simp [hr]⟩
    · rename_i h'
      have hn : ∀ y∈xs,¬p.test y=true := fun y hy h => h' (p.down (hx _ hy) h)
      have eq : above p xs=xs :=
        List.filter_eq_self.mpr fun y hy => by simp [hn _ hy]
      rw [rank_zero hn,eq,List.filter_eq_nil_iff.mpr hn]
      exact ⟨rfl,rfl⟩

theorem push_eq (hs : Sorted xs) (A : K) :
    push xs A=xs.take (rank xs (.lt A)) ++ A::xs.drop (rank xs (.lt A)+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp hs
    rw [push,rank_cons]
    by_cases h' : x<A
    · rw [ite_eq_left h',ite_eq_left ((Cut.lt_test _ _).mpr h'),ih hs]
      rfl
    · have hn : ∀ y∈xs,¬ (Cut.lt A).test y=true :=
        fun y hy h => h' (lt_trans (hx _ hy) ((Cut.lt_test _ _).mp h))
      rw [ite_eq_right h',ite_eq_right (mt (Cut.lt_test _ _).mp h'),rank_zero hn]
      rfl

end DynamicLIS.Square
