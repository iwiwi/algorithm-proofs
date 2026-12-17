module

public import Sorting.Pooling.Growth

@[expose] public section

/-!
# Comparing powers at different scales
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open Fold Gear
open Tourney (size)
set_option exponentiation.threshold 10000
namespace Growth
variable {B M x : ℝ} {m : ℕ} (t : Growth B M x m)
include t

theorem big : 10^40 ≤ x := by
  rw [t.dyadic]
  exact le_trans (show (10:ℝ)^40 ≤ 2^200 by norm_num) (pow_le_pow_right₀ (by norm_num) t.start)

theorem xp : 0 < x := lt_of_lt_of_le (by norm_num) t.big
theorem one : 1 ≤ x := le_trans (by norm_num) t.big
theorem mp : 0 < M := (pow_pos t.xp 7000).trans_le t.mass
theorem many {i : ℕ} (hi : 0 < i) : 10^40 ≤ x^i :=
  t.big.trans (le_self_pow₀ t.one hi.ne')

theorem gap {i j : ℕ} (hi : i < j) : 10^40*x^i ≤ x^j := by
  apply (mul_le_mul_of_nonneg_right t.big (pow_nonneg t.xp.le i)).trans
  rw [←pow_succ']
  exact pow_le_pow_right₀ t.one hi

theorem small {i : ℕ} (hi : i < 1000) : B*x^i ≤ 1/10^40 := by
  have hh := mul_le_mul_of_nonneg_left (t.gap hi) t.bp.le
  linarith only [hh,t.high]

theorem tiny : B ≤ 1/10^40 := by simpa using t.small (by decide : 0 < 1000)
theorem half : B ≤ 1/2 := t.tiny.trans (by norm_num)

theorem inv {i : ℕ} (hi : 1005 < i) : 1/x^i ≤ B/10^40 := by
  rw [div_le_div_iff₀ (pow_pos t.xp _) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left (t.gap hi) t.bp.le,t.low]

theorem inv_small {i : ℕ} (hi : 0 < i) : 1/x^i ≤ 1/10^40 :=
  one_div_le_one_div_of_le (by norm_num) (t.many hi)

theorem inv_gap {i j : ℕ} (h : i < j) : 10^40*(1/x^j) ≤ 1/x^i := by
  rw [mul_one_div,div_le_div_iff₀ (pow_pos t.xp _) (pow_pos t.xp _),one_mul]
  exact t.gap h

theorem up {i j : ℕ} (h : i < j) : x^i*(1/x^j) ≤ 1/10^40 := by
  rw [mul_one_div,div_le_div_iff₀ (pow_pos t.xp _) (by norm_num),mul_comm,one_mul]
  exact t.gap h

theorem down {i j : ℕ} (h : 1005 < i+j) :
    1/x^i ≤ B/10^40*x^j := by
  have hh := mul_le_mul_of_nonneg_right (t.inv h) (pow_pos t.xp j).le
  rw [pow_add,←div_div,div_mul_cancel₀ _ (pow_pos t.xp j).ne'] at hh
  exact hh

theorem enough {i : ℕ} (h : i < 7000) : 10^40*x^i ≤ M := (t.gap h).trans t.mass

theorem dyad (k : ℕ) : (size (m*k):ℝ) = x^k := by
  rw [size,Nat.cast_pow,Nat.cast_ofNat,pow_mul,t.dyadic]
theorem count (k : ℕ) : ((2^(m*k):ℕ):ℝ) = x^k := t.dyad k
theorem dyad_p (k : ℕ) : 0 < (size (m*k):ℝ) := (pow_pos t.xp k).trans_eq (t.dyad k).symm

theorem levels : 1 ≤ m*550 ∧ ((m*550:ℕ):ℝ)+1 ≤ x := by
  have he (n : ℕ) (hn : 200 ≤ n) : n*550+1 ≤ 2^n := by
    clear t
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ i hi ih => rw [pow_succ];linarith only [hi,ih]
  exact ⟨by have := t.start;linarith only [this],by rw [t.dyadic];exact_mod_cast (he m t.start)⟩

end Growth

end
end Sorting.Pooling
