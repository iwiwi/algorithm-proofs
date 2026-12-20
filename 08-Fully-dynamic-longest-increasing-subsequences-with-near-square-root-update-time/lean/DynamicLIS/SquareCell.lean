module

public import DynamicLIS.SquareEvaluate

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

def raw (xs : List K) := Value.pair (.nat xs.length) (letters xs)

def stored (xs : List K) (x : Value K) (s : STree K) (v : Bundle K) (z : Value K) :=
  Value.pair (raw xs) (.pair (.pair x (axis s)) (.pair (rows v) z))

inductive Cell (W : Nat) (b : Block K) : Value K → Prop where
  | mk {x z : Value K} : MapRep W b.keys x → MapRep W b.out z →
      Cell W b (stored b.word x b.axis b.tree z)

def outputOf (f : Code) := f.getR.getR.getR
def blockLen (f : Code) := f.getL.getL
def blockKeys (f : Code) := f.getL.getR

theorem Cell.out (hb : Cell W cell p) (hr : Runs W self f e p t) :
    ∃ z,Runs W self (outputOf f) e z (t+9) ∧ MapRep W cell.out z := by
  cases hb with
  | mk _ hz => exact ⟨_,hr.getR.getR.getR,hz⟩

theorem Cell.raw (hb : Cell W cell p) (hr : Runs W self f e p t) :
    Runs W self f.getL e (Square.raw cell.word) (t+3) := by
  cases hb
  exact hr.getL

def lenBody := Code.branch (Code.test .copy) (.sum (.thenDo hi .again) .one) .zero

theorem letters_len (hw : xs.length≤W) :
    Runs W lenBody lenBody (letters xs) (.nat xs.length) (17*xs.length+7) := by
  induction xs with
  | nil =>
    have a' : Runs W lenBody .copy (letters ([] : List K)) (.num 0) 1 := .copy
    exact a'.test_num.miss Runs.zero
  | cons a xs ih =>
    rw [List.length_cons] at hw ⊢
    have h' : Runs W lenBody .copy (letters (a::xs)) (.pair (.key a) (letters xs)) 1 := .copy
    have u' := ((Runs.right (y:=.key a)).call (ih (by omega))).sum (Runs.one (by omega)) hw
    exact ((h'.test_pair (by omega)).hit u').weaken (by omega)

def buildIndex :=
  let first := Code.fix alphBody
  Code.thenDo first (.pair .copy axisCode)

theorem buildIndex_ok (hh : xs.length<2^h) (hw : 3*(xs.length+1)≤W) :
    ∃ y,Runs W self buildIndex (letters xs)
      (.pair y (axis (blank h (alphabet xs).val).val))
      (replayCost W xs.length+axisRate W*(2*xs.length+1)+7) ∧
      MapRep W (alphabet xs).val y := by
  obtain ⟨y,hy,hn⟩ := alphabet_ok (self:=self) hw
  have ha := alphabet_bound xs
  have hk : DynamicLIS.Fits h (alphabet xs).val := ⟨alphabet_sorted _,by omega⟩
  have g' := axis_ok (self:=self) hn hk (by omega)
  have := Nat.mul_le_mul_left (axisRate W) (show 2*(alphabet xs).val.length+1≤2*xs.length+1 by omega)
  exact ⟨_,(hy.seq (Runs.copy.pair g')).weaken (by omega),hn⟩

def make :=
  let arg := Code.pair .copy (.thenDo hi buildIndex)
  let data' := Code.pair (.thenDo lo.getR (.fix lenBody)) lo.getR
  let src := Code.thenDo (.pair hi.getR lo.getR) compileStatic
  let trs := Code.thenDo (.pair lo.getL src) startRows
  Code.thenDo arg (.pair data' (.pair hi (.pair trs (.thenDo lo (.fix feedBody)))))

def makeRate (W h : Nat) := 2*(changeCost W+40)+2*axisRate W+scanRate h h+46+
  2*assembleCost W h+620

theorem make_cost (hd : d≤h) (hn : m≤2*n+1) :
    replayCost W n+axisRate W*(2*n+1)+compileCost d m n+assembleCost W d*m+
      replayCost W n+17*n+124 ≤ makeRate W h*(n+1) := by
  have h₁ : chartCost d≤chartCost h := by unfold chartCost;omega
  have h₂ := Nat.mul_le_mul (Nat.add_le_add_right h₁ 114) hd
  have h₃ := Nat.mul_le_mul (show stitchCost d+96≤stitchCost h+96 by unfold stitchCost;omega) hd
  have h₄ : scanRate d d≤scanRate h h := by unfold scanRate scanCost writeCost;omega
  have h₅ : assembleCost W d≤assembleCost W h := by
    unfold assembleCost scanCost glueCost shiftCost;omega
  have h₆ := Nat.mul_le_mul_right n (Nat.add_le_add_right h₄ 46)
  have h₇ := Nat.mul_le_mul h₅ hn
  simp only [makeRate,replayCost,compileCost,sweepCost,Nat.add_mul,Nat.mul_add,Nat.mul_one,
    Nat.mul_assoc,Nat.mul_left_comm] at h₆ h₇ ⊢
  omega

end DynamicLIS.Square
