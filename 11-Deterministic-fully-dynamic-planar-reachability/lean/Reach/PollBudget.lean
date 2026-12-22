module
public import Reach.PollParameters

@[expose] public section

/-! Explicit capacities of the query frontier, signed merges, temporary promotions and edited ledger, including the edge cases of empty graphs and repeated commands. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}

open Rails
variable {n : Nat} {B : List Nat}

theorem fifth (n : Nat) : work n = eighth n ^ 2 * period n := (Nat.pow_add _ 2 3)
theorem cubic (n : Nat) : period n = eighth n ^ 2 * eighth n := (Nat.pow_succ _ 2)
theorem linear_eighth (n : Nat) : n+2 ≤ work n * period n :=
  (Nat.mul_comm (work n) (period n)) ▸ scale.enough n

theorem mid_bounds (n : Nat) :
    1 ≤ eighth n ^ 2 ∧ eighth n ^ 2 ≤ period n ∧ period n ≤ work n :=
  ⟨Nat.pow_pos (eighth_pos _),Nat.pow_le_pow_right (eighth_pos n) (by decide),period_le _⟩

theorem supply (g : Source) :
    available (Apex.rows g) (period g.n) ≤ 96*work g.n := by
  apply Nat.le_of_mul_le_mul_right _ (period_pos g.n)
  apply Nat.le_trans (Nat.div_mul_le_self ..)
  rw [Nat.mul_assoc]
  have := Apex.rows_size g
  have := linear_eighth g.n
  omega

theorem frontier (g : Source) (l : B.length ≤ 2*period g.n) :
    countCap (Apex.rows g) (period g.n) (period g.n) (eighth g.n) B ≤ 197 * eighth g.n^2 := by
  have q : available (Apex.rows g) (period g.n) / (period g.n + 1) ≤ 96 * eighth g.n^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (period g.n))
    apply Nat.le_trans (Nat.div_mul_le_self ..)
    apply Nat.le_trans (supply _)
    rw [fifth,← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have v : B.length / (eighth g.n + 1) ≤ 2 * eighth g.n^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (eighth g.n))
    apply Nat.le_trans (Nat.div_mul_le_self ..)
    apply Nat.le_trans l
    rw [cubic,←Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have := mid_bounds g.n
  unfold countCap Rails.limit
  omega

theorem promotion (n : Nat) : markup (eighth n) + 1 ≤ 3 * eighth n^2 := by
  have := (mid_bounds n).1
  have t : eighth n ≤ eighth n^2 := Nat.le_self_pow (by decide) _
  unfold markup
  rw [←Nat.pow_two]
  omega

theorem multiplier (n : Nat) : baseFee (period n)+1+markup (eighth n) ≤ 21 * period n := by
  have := mid_bounds n
  have := promotion n
  unfold baseFee
  omega

theorem query_price (g : Source) (l : B.length ≤ 2*period g.n) :
    queryCost (Apex.rows g) (period g.n) (period g.n) (eighth g.n) B ≤ 4432*work g.n := by
  have u := frontier g l
  have q := Nat.mul_le_mul u (multiplier g.n)
  rw [Nat.mul_mul_mul_comm 197 _ 21 _,←fifth] at q
  have := supply g
  have := mid_bounds g.n
  unfold queryCost planCost perLevel
  omega

theorem edit_price (l : B.length ≤ 2*period n) :
    Rails.effort (period n) (period n) (eighth n) B ≤ 68*work n := by
  have t : line (period n) (period n) (eighth n)+1 ≤ 22*period n := by
    have := multiplier n
    unfold line width
    omega
  have q := Nat.mul_le_mul (promotion n) t
  rw [Nat.mul_mul_mul_comm 3 _ 22 _,←fifth] at q
  have := period_le n
  unfold Rails.effort tariff
  omega

end
end Reach.Poll
