module

public import Lift.SideCost

/-! # Bits for an exposed split and bounds on the rounding losses -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

variable {M k i R d m j : Nat}

theorem ticket_floor (h : Legal M k i) :
    expCost (2*M) k i ≤ expense (ticket M k i) := by
  obtain ⟨ha,hb⟩ := h
  have hk : k ≤ 2*M := by omega
  let f := fact k * fact (2*M-k)
  let t := choose M i * choose (M-i) (k-2*i) * 2^(k-2*i)
  have hp : 0 < t := Nat.mul_pos (Nat.mul_pos (choose_pos (by omega)) (choose_pos (by omega)))
    (Nat.pow_pos (by omega))
  have hf : 0 < f := Nat.mul_pos (fact_pos _) (fact_pos _)
  have he : ways M k i = f*t := by rw [ways, ite_eq_left ⟨ha,hb⟩]
  have hc := ticket_covers (M:=M) (k:=k) (i:=i) (by rw [he]; exact Nat.mul_pos hf hp)
  have hm : fact (2*M) = choose (2*M) k * f := by
    rw [← choose_mul_fact hk,Nat.mul_assoc]
  rw [he,full,hm,← Nat.mul_assoc,Nat.mul_comm f t,← Nat.mul_assoc _ t f] at hc
  have hy := Nat.le_of_mul_le_mul_right (Nat.le_of_lt hc) hf
  have hu := split_prob_le_expCost ha hb
  rw [rat_div_le_iff (rat_natCast_pos (choose_pos hk)),Rat.mul_comm,
    Rat.div_def, ← Rat.mul_assoc, ← Rat.div_def,rat_le_div_iff (expCost_pos _ _ _)] at hu
  apply Rat.le_of_mul_le_mul_right _ (rat_natCast_pos hp)
  rw [Rat.mul_comm (expCost _ _ _)]
  apply Rat.le_trans hu
  rw [expense,← Rat.natCast_mul,← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (by rw [Nat.mul_comm _ (2*M+1)];exact hy)

def bottom (R : Nat) := 2^(6*R)
def depthBill (R d : Nat) := 120*R*(2^d-1)

theorem depth_step (R k : Nat) :
    depthBill R (k+1) = 120*R + depthBill R k + depthBill R k := by
  have h := Nat.pow_pos (a:=2) (n:=k) (by decide)
  unfold depthBill;rw [Nat.pow_succ,show 2^k*2-1=1+(2^k-1)+(2^k-1) by omega]
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]

theorem expense_le {a b : Nat} (h : a≤b) : expense a ≤ expense b :=
  Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) h)

theorem side_width (he : m = bottom R) (hd : d≤32*R) : width d m ≤ 2^(38*R) := by
  rw [width_eq,he,bottom,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem count_bit (hr : 1≤R) (h : k ≤ 2^(38*R)) : k+1 ≤ 2^(39*R) := by
  have hx := Nat.pow_pos (a:=2) (n:=38*R) (by decide)
  apply Nat.le_trans _ (Nat.pow_le_pow_right (i:=38*R+1) (by decide) (by omega))
  rw [Nat.pow_succ];omega

theorem split_bit (hr : 1≤R) (h : k ≤ 2^(38*R)) : 2*(k+1) ≤ 2^(40*R) := by
  have hx := count_bit hr h
  apply Nat.le_trans _ (Nat.pow_le_pow_right (i:=39*R+1) (by decide) (by omega))
  rw [Nat.pow_succ];omega

theorem ordinary_cap (hr : 1≤R) (h : 2*M ≤ 2^(38*R)) (hk : k≤2*M) (i : Nat) :
    expense (ticket M k i)*ordinary M k i ≤ expense (120*R) := by
  have ha := Rat.natCast_le_natCast.mpr (count_bit hr (Nat.le_trans (Nat.sub_le (2*M) k) h))
  have hb := Rat.natCast_le_natCast.mpr (count_bit hr (Nat.le_trans hk h))
  have hc := Rat.natCast_le_natCast.mpr (split_bit hr h)
  have hl := cap_mul ha hb (rat_natCast_nonneg _) (rat_natCast_nonneg _)
  have hd := Rat.le_trans (transition_cap M k i) hc
  have ho := cap_mul hl hd (loss_nn (2*M) k)
    (rat_mul_nonneg (Rat.le_of_lt (expense_pos _)) (transition_nn _ _ _))
  apply Rat.le_trans _ (Rat.le_trans ho (c:=expense (120*R)) ?_)
  · unfold ordinary loss; grind
  · change expense (39*R)*expense (39*R)*expense (40*R) ≤ _
    rw [← expense_add,← expense_add]
    exact expense_le (by omega)

theorem factor_zero (hr : 1≤R) (he : m = bottom R) (hd : d≤32*R) :
    factor m d ≤ 2^(depthBill R d) := by
  induction d with
  | zero => simp [factor,depthBill]
  | succ d ih =>
    have hx : 2*width d m ≤ 2^(38*R) := side_width he hd
    have hb := Nat.le_trans (split_bit hr hx)
      (Nat.pow_le_pow_right (j:=120*R) (by decide) (by omega))
    have ha := ih (by omega)
    rw [factor,depth_step,Nat.pow_add,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hb ha) ha

end VariableTree.Analysis
