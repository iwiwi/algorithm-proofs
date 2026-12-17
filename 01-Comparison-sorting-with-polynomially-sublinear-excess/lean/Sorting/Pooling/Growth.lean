module

public import Sorting.Pooling.Run

@[expose] public section

/-!
# A common dyadic scale with an explicit cutoff
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open scoped Classical

def cutoff : ℝ := 1/(((2:ℝ)^200)^1000)

structure Growth (B M x : ℝ) (m : ℕ) : Prop where
  bp : 0 < B
  start : 200 ≤ m
  dyadic : x = 2^m
  high : B*x^1000 ≤ 1
  low : 1 ≤ B*x^1005
  mass : x^7000 ≤ M

theorem cutoff_pos : 0 < cutoff := by unfold cutoff;positivity

theorem cutoff_small : cutoff ≤ 1/1000 :=
  one_div_le_one_div_of_le (by norm_num) (le_trans
    (show (1000:ℝ) ≤ 2^200 by norm_num) (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)))

variable {B M x : ℝ} {m : ℕ}

theorem choose_dyadic (hp : 0 < B) (ht : B ≤ cutoff) :
    ∃ m : ℕ, 200 ≤ m ∧ B*((2:ℝ)^m)^1000 ≤ 1 ∧ 1 ≤ B*((2:ℝ)^m)^1005 := by
  have hh : ∃ j : ℕ, 1 < B*((2:ℝ)^j)^1000 := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/B) (show (1:ℝ)<2 by norm_num)
    exact ⟨j,(div_lt_iff₀' hp).mp (hj.trans_le
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)))⟩
  let n := Nat.find hh
  have he : 1 < B*((2:ℝ)^n)^1000 := Nat.find_spec hh
  have hn : 200 < n := by
    by_contra! hv
    exact he.not_ge ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hv) _) hp.le).trans
      ((le_div_iff₀ (by positivity)).mp ht))
  let m := n-1
  have hm : m+1 = n := by unfold m;omega
  have hs : 200 ≤ m := by omega
  have hl : B*((2:ℝ)^m)^1000 ≤ 1 := le_of_not_gt (Nat.find_min hh (show m < n by omega))
  refine ⟨m,hs,hl,?_⟩
  rw [←hm,pow_succ _ m,mul_pow] at he
  have hd : (2:ℝ)^1000 ≤ ((2:ℝ)^m)^5 := by
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [show 1005=1000+5 by rfl,pow_add]
  exact he.le.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd (by positivity)) hp.le)

theorem growth (hp : 0 < B) (ht : B ≤ cutoff) (hm : 1/(Pair.margin B)^200 ≤ M) :
    ∃ x m, Growth B M x m := by
  obtain ⟨m,h₀,h₁,h₂⟩ := choose_dyadic hp ht
  refine ⟨2^m,m,hp,h₀,rfl,h₁,h₂,?_⟩
  have he : Pair.margin B ≤ B := by unfold Pair.margin;linarith only [hp]
  have ht₁ : (Pair.margin B)^200 ≤ B^7 :=
    (pow_le_pow_left₀ (Pair.margin_p hp).le he _).trans
      (pow_le_pow_of_le_one hp.le (ht.trans (cutoff_small.trans (by norm_num))) (by decide))
  apply le_trans _ hm
  rw [le_div_iff₀ (pow_pos (Pair.margin_p hp) _)]
  apply le_trans (mul_le_mul_of_nonneg_left ht₁ (by positivity))
  have hh := pow_le_pow_left₀ (by positivity) h₁ 7
  rw [mul_pow,←pow_mul,one_pow,mul_comm] at hh
  exact hh

end
end Sorting.Pooling
