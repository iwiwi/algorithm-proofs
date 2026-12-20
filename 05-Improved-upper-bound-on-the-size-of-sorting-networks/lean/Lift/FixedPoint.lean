module

public import Lift.ExpSeries

/-! # Outward rounding in nonnegative fixed-point arithmetic -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Fixed

open SmallRatio

structure Pair where
  lo : Nat
  hi : Nat

def one (U : Nat) : Pair := ⟨U,U⟩
def zero : Pair := ⟨0,0⟩
def add (a b : Pair) : Pair := ⟨a.lo+b.lo,a.hi+b.hi⟩
def divide (a : Pair) (d : Nat) : Pair := ⟨a.lo/d,ceilQuot a.hi d⟩
def times (U : Nat) (a b : Pair) : Pair := ⟨a.lo*b.lo/U,ceilQuot (a.hi*b.hi) U⟩
def multiple (n : Nat) (a : Pair) : Pair := ⟨n*a.lo,n*a.hi⟩

def read (U x : Nat) : Rat := (x:Rat)/U
def Holds (U : Nat) (a : Pair) (t : Rat) := (a.lo:Rat) ≤ t*U ∧ t*U ≤ a.hi

variable {U d : Nat} {a b : Pair} {x y : Rat}

theorem rounded (x : Nat) {d : Nat} (hd : 0<d) :
    ((x/d : Nat):Rat)*d ≤ (x:Rat) ∧ (x:Rat) ≤ (ceilQuot x d:Rat)*d := by
  simp only [← Rat.natCast_mul,Rat.natCast_le_natCast]
  refine ⟨Nat.div_mul_le_self x d,?_⟩
  have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((x+d-1)/d))
  rw [Nat.succ_mul] at h
  unfold ceilQuot;omega

theorem Holds.reads (h : Holds U a x) (hu : 0<U) : read U a.lo ≤ x ∧ x ≤ read U a.hi :=
  ⟨(rat_div_le_iff (rat_natCast_pos hu)).mpr h.1,(rat_le_div_iff (rat_natCast_pos hu)).mpr h.2⟩

theorem Holds.nonnegative (h : Holds U a x) (hu : 0<U) : 0≤x :=
  Rat.le_trans (rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_pos hu)) (h.reads hu).1

theorem unit (U : Nat) : Holds U (one U) 1 := by unfold Holds one;grind

theorem empty (U : Nat) : Holds U zero 0 := by simp only [Holds,zero];grind

theorem exact_value {U : Nat} (hu : 0<U) (n : Nat) :
    Holds U ⟨n,n⟩ (read U n) := by
  have he := rat_div_mul_cancel (a:=(n:Rat)) (Rat.ne_of_gt (rat_natCast_pos hu))
  simp only [Holds,read];grind

theorem Holds.plus (h : Holds U a x) (k : Holds U b y) : Holds U (add a b) (x+y) := by
  simp only [Holds,add,Rat.natCast_add] at *;grind

theorem Holds.mul (h : Holds U a x) (k : Holds U b y) (hu : 0<U) :
    Holds U (times U a b) (x*y) := by
  have h₀ := rounded (a.lo*b.lo) hu
  have h₁ := rounded (a.hi*b.hi) hu
  have h₂ := Rat.mul_le_mul_of_nonneg_right h.1 (rat_natCast_nonneg b.lo)
  have h₃ := Rat.mul_le_mul_of_nonneg_left k.1
    (rat_mul_nonneg (h.nonnegative hu) (rat_natCast_nonneg U))
  have h₄ := Rat.mul_le_mul_of_nonneg_right h.2
    (rat_mul_nonneg (k.nonnegative hu) (rat_natCast_nonneg U))
  have h₅ := Rat.mul_le_mul_of_nonneg_left k.2 (rat_natCast_nonneg a.hi)
  rw [Rat.natCast_mul] at h₀ h₁
  simp only [Holds,times]
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (rat_natCast_pos hu) <;> grind

theorem Holds.quot (h : Holds U a x) (hd : 0<d) : Holds U (divide a d) (x/d) := by
  have h₀ := (rounded a.lo hd).1
  have h₁ := (rounded a.hi hd).2
  have h₂ := congrArg (fun z => z*(U:Rat)) (rat_div_mul_cancel (a:=x)
    (Rat.ne_of_gt (rat_natCast_pos hd)))
  simp only [Holds,divide] at *
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (rat_natCast_pos hd) <;> grind

theorem Holds.scale (h : Holds U a x) (n : Nat) : Holds U (multiple n a) (n*x) := by
  have h₀ := Rat.mul_le_mul_of_nonneg_left h.1 (rat_natCast_nonneg n)
  have h₁ := Rat.mul_le_mul_of_nonneg_left h.2 (rat_natCast_nonneg n)
  simp only [Holds,multiple,Rat.natCast_mul];grind

theorem next (n U : Nat) : read U (n+1) = read U n+1/U := by
  unfold read
  rw [Rat.natCast_add,← rat_div_add_div]
  rfl

end Fixed

end VariableTree.Analysis
