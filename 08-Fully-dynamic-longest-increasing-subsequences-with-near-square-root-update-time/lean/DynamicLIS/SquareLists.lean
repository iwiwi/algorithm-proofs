module

public import DynamicLIS.SquareSlots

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

def splitBody :=
  let base := Code.pair .zero lo
  let next := Code.thenDo (.pair lo.getR (.diff hi .one)) .again
  let step := Code.thenDo (.pair lo.getL next) (.pair (.pair lo hi.getL) hi.getR)
  Code.branch (.lt .zero hi) (.branch lo.test step base) base

def cutCode := Code.fix splitBody
def parts (xs : List K) (i : Nat) := Value.pair (letters (xs.take i)) (letters (xs.drop i))

theorem split_body (hw : 0<W) (hi' : i≤W) (xs : List K) :
    Runs W splitBody splitBody (.pair (letters xs) (.nat i)) (parts xs i)
      (60*min i xs.length+21) := by
  induction i generalizing xs with
  | zero =>
    have u' : Runs W splitBody hi (.pair (letters xs) (.nat 0)) _ 1 := .right
    have test := Runs.zero.lt u' hw
    exact (test.test_no (by decide) (Runs.zero.pair Runs.left)).weaken (by omega)
  | succ i ih =>
    have l' : Runs W splitBody lo (.pair (letters xs) (.nat (i+1))) _ 1 := .left
    have r' : Runs W splitBody hi (.pair (letters xs) (.nat (i+1))) _ 1 := .right
    have test := Runs.zero.lt r' hw
    cases xs with
    | nil =>
      exact (test.test_yes (by omega) (l'.test_num.miss (Runs.zero.pair l'))).weaken
        (by omega)
    | cons A xs =>
      have next := (l'.getR.pair (r'.diff (Runs.one hw) (by omega) hi')).call (ih (by omega) xs)
      have step := l'.getL.pair next
      have t' : Runs W splitBody hi (.pair (.key A) (parts xs i)) _ 1 := .right
      have body := step.seq ((Runs.left.pair t'.getL).pair t'.getR)
      exact (test.test_yes (by omega) ((l'.test_pair hw).hit body)).weaken
        (by rw [List.length_cons];omega)

theorem cut_run (hw : 0<W) (hi' : i≤W) (xs : List K) :
    Runs W self cutCode (.pair (letters xs) (.nat i)) (parts xs i)
      (60*min i xs.length+22) := (split_body hw hi' xs).fix

def appendBody :=
  let rest := Code.thenDo (.pair lo.getR hi) .again
  Code.branch lo.test (.pair lo.getL rest) hi
def appendCode := Code.fix appendBody

theorem append_run {T : Type} (enc : T→Value K) (hw : 0<W) (us vs : List T) :
    Runs W self appendCode (.pair (tape enc us) (tape enc vs)) (tape enc (us++vs))
      (24*us.length+8) := by
  suffices Runs W appendBody appendBody (.pair (tape enc us) (tape enc vs))
      (tape enc (us++vs)) (24*us.length+7) from this.fix
  induction us with
  | nil =>
    have l' : Runs W appendBody lo (.pair (tape enc []) (tape enc vs)) _ 1 := .left
    exact l'.test_num.miss Runs.right
  | cons a us ih =>
    have l' : Runs W appendBody lo (.pair (tape enc (a::us)) (tape enc vs)) _ 1 := .left
    have rest := (l'.getR.pair Runs.right).call ih
    exact ((l'.test_pair hw).hit (l'.getL.pair rest)).weaken (by rw [List.length_cons];omega)

def trimCode := Code.thenDo (.pair lo ltCount) (Flat.erase hi)

theorem trim_eq (hs : Sorted xs) (A : K) :
    trim xs A=xs.take (rank xs (.lt A)) ++ xs.drop (rank xs (.lt A)+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp hs
    rw [trim,rank_cons]
    by_cases h' : x<A
    · rw [ite_eq_left h',ite_eq_left ((Cut.lt_test _ _).mpr h'),ih hs]
      rfl
    · have hn : ∀ y∈xs,¬ (Cut.lt A).test y=true :=
        fun y hy h => h' (lt_trans (hx _ hy) ((Cut.lt_test _ _).mp h))
      rw [ite_eq_right h',ite_eq_right (mt (Cut.lt_test _ _).mp h'),rank_zero hn]
      rfl

theorem trim_ok (hx : MapRep W xs x) (hs : Sorted xs) (hw : 3*(xs.length+1)≤W) (A : K) :
    ∃ y,Runs W self trimCode (.pair x (.key A)) y (changeCost W+20) ∧ MapRep W (trim xs A) y := by
  have h : 3≤W := by omega
  have eng := engine (K:=K) h
  let ix := rank xs (.lt A)
  have hi' : ix≤xs.length := rank_le_length _ _
  have he : edited xs ix (ix+1) []=trim xs A := by rw [edited,List.append_nil,trim_eq hs]
  have ht : 3*(edited xs ix (ix+1) []).length≤W := by
    rw [he];have := (trim_near xs A).1.sub.length_le;omega
  obtain ⟨z,hz,hn⟩ := eng.mixer.splice (self:=self) (Flat.cutter _ _) hx.root ⟨_,Flat.vacant_node⟩
    trivial hx.fits (i:=ix) (j:=ix+1) (by omega) trivial ht
  rw [he] at ht hn
  have r' : Runs W self hi (.pair x (.nat ix)) _ 1 := .right
  have step := ((Runs.left.pair (r'.pair (r'.sum (Runs.one (by omega)) (by omega)))).pair
    empty_ok).seq hz
  have arg := Runs.left.pair (rank_lt (self:=self) hx hs h A)
  exact ⟨_,(arg.seq step).weaken (by unfold changeCost;omega),hn,ht⟩

end DynamicLIS.Square
