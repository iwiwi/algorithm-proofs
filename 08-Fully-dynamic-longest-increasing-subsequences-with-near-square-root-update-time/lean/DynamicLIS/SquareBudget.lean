module

public import DynamicLIS.SquareRates

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.Dual
open Machine

variable {K : Type} {x y z v p q : Value K} {h g : Heap K} {a c : Code}
  {i j k m n W t u b : Nat} {ed : Edit K} {ws xs ys part : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

def scaleWords (n : Nat) := (logFactor n)^2*(n+1)
def initialTicks (n : Nat) := 3000000000*scaleWords n
def editTicks (n b : Nat) := 700000000*(logFactor n)^2*b
def arena (n : Nat) := 80000000000*scaleWords n

theorem scale_min (n : Nat) : n+1≤scaleWords n := by
  simpa [scaleWords] using Nat.mul_le_mul_right (n+1)
    (show 1≤(logFactor n)^2 from Nat.pow_pos (log_pos n))

theorem Scale.quadratic (hs : Scale n b) : (depth b)^2≤100*(logFactor n)^2 := by
  have h := Nat.mul_le_mul hs.log hs.log
  rw [Nat.pow_two,Nat.pow_two]
  exact Nat.le_trans h (Nat.le_of_eq (by grind))

theorem Scale.prep (hs : Scale n b) : generation b≤initialTicks n := by
  have h := Nat.mul_le_mul hs.quadratic hs.upper
  calc
    _ ≤ 7154455 * ((depth b)^2*(b*b)) := by simpa [Nat.mul_assoc] using generation_le hs.pos
    _ ≤ 7154455 * (100*(logFactor n)^2*(4*(n+1))) := Nat.mul_le_mul_left _ h
    _ = 2861782000*scaleWords n := by unfold scaleWords;grind
    _ ≤ initialTicks n := Nat.mul_le_mul_right _ (by decide)

theorem Scale.update (hs : Scale n b) : allowance b≤editTicks n b := by
  apply Nat.le_trans (allowance_le hs.pos)
  apply Nat.mul_le_mul_right
  have h := hs.quadratic
  omega

theorem Scale.fit (hs : Scale n b) : allowance b≤generation b ∧ preparation b≤generation b := by
  have h := Nat.mul_le_mul_right (allowance b) hs.pos
  rw [Nat.one_mul] at h
  unfold generation
  omega

theorem Scale.capacity (hs : Scale n b) : 48+6*generation b+n+20*generation b≤arena n := by
  have ht := hs.prep
  have hn := scale_min n
  unfold initialTicks at ht
  unfold arena
  omega

theorem Scale.limit_bound (hs : Scale n b) : limit b≤arena n := by
  have h := hs.word
  have hn := scale_min n
  unfold arena
  omega

end DynamicLIS.Square.Dual
