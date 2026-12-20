module

public import DynamicLIS.SquareSplice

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

def isKey (f : Code) := Code.thenDo f (.op .isKey)

theorem someKey (ha : Runs W self f x (.key A) t) (hp : 0<W) :
    Runs W self (isKey f) x (.ofBool true) (t+3) := ha.seq (.atom .isKey hp)

theorem noKey (ha : Runs W self f x (.nat i) t) :
    Runs W self (isKey f) x (.ofBool false) (t+3) := ha.seq (.atom .isKey (Nat.zero_le _))

def flipKey := Code.branch (isKey hi) (.branch (.lt ltCount leCount) ex add) lo
def flipCost (W : Nat) := changeCost W+2*rankCost W+18

theorem flipKey_ok (hx : MapRep W xs x) (hs : Sorted xs) (hw : 3*(xs.length+1)≤W)
    (v : Option K) :
    ∃ z,Runs W self flipKey (.pair x (opt v)) z (flipCost W) ∧ MapRep W (toggle xs v) z := by
  have h : 3≤W := by omega
  cases v with
  | none =>
    have h' : Runs W self hi (.pair x (opt none)) (.nat 0) 1 := .right
    exact ⟨_,((noKey h').miss Runs.left).weaken (by unfold flipCost;omega),hx⟩
  | some A =>
    have h' : Runs W self hi (.pair x (opt (some A))) (.key A) 1 := .right
    have test := (rank_lt (self:=self) hx hs h A).lt (rank_le hx hs h A) (by omega)
    rw [toggle]
    split
    · rename_i hi'
      obtain ⟨z,hz,hz'⟩ := ex_ok (self:=self) hx hs A h
      exact ⟨_,((someKey h' (by omega)).hit (test.test_yes hi' hz)).weaken
        (by unfold flipCost;omega),hz'⟩
    · rename_i hi'
      obtain ⟨z,hz,hz'⟩ := add_ok (self:=self) hx hs A hw
      exact ⟨_,((someKey h' (by omega)).hit (test.test_no hi' hz)).weaken
        (by unfold flipCost;omega),hz'⟩

def tape {T : Type} (enc : T → Value K) : List T → Value K
  | [] => .nat 0
  | x::xs => .pair (enc x) (tape enc xs)

abbrev letters (xs : List K) := tape Value.key xs

def alphBody := Code.branch (Code.test .copy) (.thenDo (.pair (.thenDo hi .again) lo) add) empty
def feedBody := Code.branch hi.test (.thenDo (.pair (.thenDo (.pair lo hi.getL) top) hi.getR)
  .again) lo
def replayCost (W n : Nat) := (changeCost W+40)*n+20

theorem alphabet_ok (hw : 3*(xs.length+1)≤W) :
    ∃ z,Runs W self (.fix alphBody) (letters xs) z (replayCost W xs.length) ∧
      MapRep W (alphabet xs).val z := by
  suffices ∃ z,Runs W alphBody alphBody (letters xs) z ((changeCost W+40)*xs.length+19) ∧
      MapRep W (alphabet xs).val z by
    obtain ⟨z,hz,hn⟩ := this
    exact ⟨_,hz.fix,hn⟩
  induction xs with
  | nil =>
    have h' : Runs W alphBody .copy (letters ([] : List K)) (.num 0) 1 := .copy
    exact ⟨_,(h'.test_num.miss empty_ok).weaken (by omega),nil _ _⟩
  | cons A xs ih =>
    rw [List.length_cons] at hw ⊢
    obtain ⟨z,hz,hn⟩ := ih (by omega)
    obtain ⟨z',ha,hb⟩ := add_ok (self:=alphBody) hn (alphabet_sorted _) A
      (by have := alphabet_bound xs;omega)
    have h' : Runs W alphBody .copy (letters (A::xs)) (.pair (.key A) (letters xs)) 1 := .copy
    exact ⟨_,((h'.test_pair (by omega)).hit (((Runs.right.call hz).pair Runs.left).seq ha)).weaken
      (by rw [Nat.mul_succ];omega),hb⟩

theorem feed_ok (hx : MapRep W xs x) (hs : Sorted xs) (hw : 3*(xs.length+ys.length+1)≤W) :
    ∃ z,Runs W self (.fix feedBody) (.pair x (letters ys)) z (replayCost W ys.length) ∧
      MapRep W (run xs ys) z := by
  suffices ∃ z,Runs W feedBody feedBody (.pair x (letters ys)) z ((changeCost W+40)*ys.length+19)
      ∧ MapRep W (run xs ys) z by
    obtain ⟨z,hz,hn⟩ := this
    exact ⟨_,hz.fix,hn⟩
  induction ys generalizing x xs with
  | nil =>
    have h' : Runs W feedBody hi (.pair x (letters ([] : List K))) (.num 0) 1 := .right
    exact ⟨_,(h'.test_num.miss Runs.left).weaken (by omega),hx⟩
  | cons A ys ih =>
    rw [List.length_cons] at hw ⊢
    obtain ⟨z,hz,hn⟩ := top_ok (self:=feedBody) hx hs A (by omega)
    have hn' : (push xs A).length≤xs.length+1 := run_bound hs [A]
    obtain ⟨z',ha,hb⟩ := ih hn (push_sorted _ hs) (by omega)
    have h' : Runs W feedBody hi (.pair x (letters (A::ys))) (.pair (.key A) (letters ys)) 1 := .right
    exact ⟨_,((h'.test_pair (by omega)).hit
      ((((Runs.left.pair h'.getL).seq hz).pair h'.getR).call ha)).weaken
        (by rw [Nat.mul_succ];omega),hb⟩

end DynamicLIS.Square
