module

public import Sorting.Pooling.Batch

@[expose] public section

/-!
# Sizes for the discrete reduction
-/

namespace Sorting.Pooling
open Finset

noncomputable section

structure Policy where
  c : Params
  θ : ℝ
  b : ℝ
  k : ℕ
  t : ℕ
  tp : 10 ≤ t
  start : c.start ≤ t
  size : k+2*c.p+5 ≤ t
  θp : 0 < θ
  θk : (k:ℝ)*θ ≤ 1
  bp : 0 < b
  b1 : b ≤ 1
  bt : 1/(t:ℝ) ≤ b
  finish : 1 ≤ tangent b ((t:ℝ)^θ)
  solve : ContinuousRound c θ b

def degree (k p : ℕ) := 2*k+6*p+21

namespace Policy
variable (q : Policy)

def G : ℕ := q.t^(q.k+2*q.c.p+5)
def J : ℕ := q.t^7
def H : ℕ := q.t^(2*q.c.p)
def X : ℝ := (q.t:ℝ)^4
def m : ℕ := q.t^(q.k+4*q.c.p+14)
def h : ℕ := q.G*(q.m+1)

theorem tp' : 0 < q.t := by have := q.tp;omega
theorem t1 : 1 ≤ (q.t:ℝ) := Nat.one_le_cast.mpr q.tp'
theorem pos : 0 < (q.t:ℝ) := Nat.cast_pos.mpr q.tp'
theorem t10 : 10 ≤ (q.t:ℝ) := by exact_mod_cast q.tp
theorem gp : 0 < q.G := Nat.pow_pos q.tp'
theorem jp : 0 < q.J := Nat.pow_pos q.tp'
theorem hp : 0 < q.H := Nat.pow_pos q.tp'
theorem mp : 0 < q.m := Nat.pow_pos q.tp'
theorem tm : q.t ≤ q.m := Nat.le_self_pow (by omega) _
theorem X5 : 5 ≤ q.X := le_trans (show (5:ℝ) ≤ q.t by linarith only [q.t10])
  (le_self_pow₀ q.t1 (by decide : (4:ℕ) ≠ 0))
theorem Xp : 0 < q.X := pow_pos q.pos _
theorem H1 : 1 ≤ (q.H:ℝ) := Nat.one_le_cast.mpr q.hp

theorem scale : (q.G:ℝ) = (q.t:ℝ)^q.k*q.t*q.X*q.H := by
  unfold G X H
  rw [Nat.cast_pow,Nat.cast_pow,show q.k+2*q.c.p+5=q.k+1+4+2*q.c.p by omega,
    pow_add,pow_add,pow_succ]

theorem logsize : q.X*lg q.G ≤ q.J := by
  have ht : lg q.t ≤ (q.t:ℝ)^2 := by
    unfold lg Real.logb
    rw [div_le_iff₀ (by linarith only [ln2_half] : 0 < Real.log 2)]
    have h := mul_le_mul_of_nonneg_right ln2_half (pow_nonneg q.pos.le 2)
    nlinarith only [h,q.t10,Real.log_le_sub_one_of_pos q.pos]
  have hu : lg q.G ≤ (q.t:ℝ)^3 := by
    unfold G lg
    rw [Nat.cast_pow,Real.logb_pow,pow_succ',pow_two]
    exact mul_le_mul (Nat.cast_le.mpr q.size) (by rwa [← pow_two])
      (lg_nonneg q.t1) q.pos.le
  apply le_trans (mul_le_mul_of_nonneg_left hu q.Xp.le)
  unfold X J
  rw [Nat.cast_pow,← pow_add]

theorem cell_cost : ((q.G+1)*(q.J+1)*(q.H*2))*q.t ≤ q.m := by
  have ha : q.G+1 ≤ 2*q.G := by have := q.gp;omega
  have hb : q.J+1 ≤ 2*q.J := by have := q.jp;omega
  have he : q.m = q.G*q.J*q.H*q.t*q.t := by
    unfold m G J H
    rw [← pow_add,← pow_add,← pow_succ,← pow_succ]
    congr 1
    omega
  calc
    _ ≤ 2*q.G*(2*q.J)*(q.H*2)*q.t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb))
    _ = q.G*q.J*q.H*q.t*8 := by ring
    _ ≤ _ := by
      rw [he]
      exact Nat.mul_le_mul_left _ (by have := q.tp;omega)

theorem overhead : (q.h+q.m)*q.t ≤ q.t^degree q.k q.c.p := by
  have he : q.t^degree q.k q.c.p = q.G*q.m*q.t*q.t := by
    unfold degree G m
    rw [← pow_add,← pow_succ,← pow_succ]
    congr 1
    omega
  calc
    _ ≤ (q.G*(q.m+q.m)+q.G*q.m)*q.t :=
      Nat.mul_le_mul_right _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left q.mp _)) (Nat.le_mul_of_pos_left _ q.gp))
    _ = q.G*q.m*q.t*3 := by ring
    _ ≤ _ := by
      rw [he]
      exact Nat.mul_le_mul_left _ (by have := q.tp;omega)

end Policy

end
end Sorting.Pooling
