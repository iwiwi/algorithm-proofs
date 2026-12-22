module
public import Reach.PollAnswer

@[expose] public section

/-! Use one integer scale for the phase length, reserve spacing, and boundary mass cutoff. A power of two suffices and can be computed by counting binary digits. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}

def exponent (n : Nat) := (digits n).length/8 + 1
def eighth (n : Nat) := 2 ^ exponent n
def period (n : Nat) := eighth n ^ 3
def work (n : Nat) := eighth n ^ 5
def height (n : Nat) := Bracket.depth (48*(n+2))

theorem digits_lower (n : Nat) : 2^(digits n).length ≤ n+1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [digits]; decide
    | succ n =>
      rw [digits,List.length_append,List.length_singleton,Nat.pow_succ]
      have := ih (n/2) (by omega)
      omega

theorem eighth_ge (n : Nat) : 2 ≤ eighth n :=
  Nat.le_trans (Nat.le_of_eq (Nat.pow_one 2).symm)
    (Nat.pow_le_pow_right (by decide) (by unfold exponent; omega))

theorem eighth_pos (n : Nat) : 0 < eighth n := Nat.lt_of_lt_of_le (by decide) (eighth_ge _)

theorem period_ge (n : Nat) : 6 ≤ period n :=
  Nat.le_trans (show 6 ≤ 2^3 by decide) (Nat.pow_le_pow_left (eighth_ge _) 3)

theorem period_pos (n : Nat) : 0 < period n := Nat.pow_pos (eighth_pos n)

theorem period_le (n : Nat) : period n ≤ work n :=
  Nat.pow_le_pow_right (eighth_pos n) (by decide)

theorem eighth_bounds (n : Nat) :
    n+2 ≤ eighth n ^ 8 ∧ eighth n ^ 8 ≤ 2^8 * (n+2) := by
  rw [eighth,←Nat.pow_mul]
  constructor
  · exact Nat.le_trans (Bracket.digits_cover n)
      (Nat.pow_le_pow_right (by decide) (by unfold exponent; omega))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_trans (digits_lower n) (Nat.le_succ _)))
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold exponent; omega)

theorem scale : Routine.Scale 5 8 period work 8 := by
  have hi (n : Nat) : eighth n ^ 8 ≤ factor n 8 * (n+2) :=
    Nat.le_trans (eighth_bounds n).2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (large_log _) _))
  refine ⟨by decide,fun n => ?_,fun n => ?_,fun n => ?_⟩
  · rw [period,work,←Nat.pow_add]
    exact (eighth_bounds n).1
  · rw [period,work,←Nat.pow_add]; exact hi n
  rw [work,←Nat.pow_mul,Nat.mul_comm 5 8,Nat.pow_mul]
  apply Nat.le_trans (Nat.pow_le_pow_left (hi n) 5)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (factor_pos ..) (by decide))

end
end Reach.Poll
