module

public import Lift.Criterion

/-! # Integer upper bounds on split charges -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {d j m : Nat}

/-- Numerator of the split probability over denominator (2M)!. -/
def ways (M k i : Nat) : Nat :=
  fact k * fact (2*M-k) * (if 2*i ≤ k ∧ k ≤ M+i then
    choose M i * choose (M-i) (k-2*i) * 2^(k-2*i) else 0)

theorem transition_eq (M k i : Nat) :
    transition M k i = (ways M k i:Rat) / fact (2*M) := by
  unfold ways transition; simp only [Rat.natCast_mul]

theorem transition_nn (M k i : Nat) : 0 ≤ transition M k i := by
  rw [transition_eq,Rat.div_def]
  exact rat_mul_nonneg (nn _) (Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos (fact_pos _))))

theorem ways_le (M k i : Nat) : ways M k i ≤ fact (2*M) := by
  unfold ways
  by_cases h : 2*i ≤ k ∧ k ≤ M+i
  · have hn : k ≤ 2*M := by omega
    rw [← words_split_count]
    have hw := List.countP_le_length (p:=fun y => weight (leftHalf y) == i)
      (l:=wordsOfWeight (2*M) k)
    rw [wordsOfWeight_length] at hw
    apply Nat.le_trans (Nat.mul_le_mul_left _ hw)
    rw [Nat.mul_comm,← Nat.mul_assoc,choose_mul_fact hn]; exact Nat.le_refl _
  · rw [ite_eq_right h,Nat.mul_zero]; exact Nat.zero_le _

def full (M : Nat) := (2*M+1)*fact (2*M)

/-- Round the base-two logarithm of (2M+1)/transition upwards.
A split of zero probability may use any nonnegative value. -/
def ticket (M k i : Nat) : Nat := (full M / ways M k i).log2 + 1

theorem ticket_le (M k i : Nat) : ticket M k i ≤ full M + 1 :=
  Nat.succ_le_succ (Nat.le_trans (Nat.log2_le_self _) (Nat.div_le_self _ _))

theorem ticket_covers {M k i : Nat} (h : 0 < ways M k i) :
    full M < 2^(ticket M k i)*ways M k i :=
  Nat.lt_mul_of_div_lt Nat.lt_log2_self h

theorem overhead (M k i : Nat) : 2^(ticket M k i)*ways M k i ≤ 2*full M := by
  by_cases h : 0 < ways M k i
  · have ha : ways M k i ≤ full M := Nat.le_trans (ways_le M k i)
      (Nat.le_mul_of_pos_left _ (by omega))
    have hd := Nat.div_pos ha h
    have hl := Nat.log2_self_le (Nat.ne_of_gt hd)
    have hc := Nat.le_trans (Nat.mul_le_mul_left _ hl) (Nat.mul_div_le _ _)
    rw [ticket,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.mul_comm _ (ways M k i)]
    exact Nat.mul_le_mul_left 2 hc
  · rw [show ways M k i=0 by omega,Nat.mul_zero]; exact Nat.zero_le _

theorem transition_cap (M k i : Nat) :
    expense (ticket M k i)*transition M k i ≤ ((2*(2*M+1):Nat):Rat) := by
  rw [expense,transition_eq,Rat.div_def,← Rat.mul_assoc,← Rat.div_def]
  apply (rat_div_le_iff (rat_natCast_pos (fact_pos _))).mpr
  rw [← Rat.natCast_mul,← Rat.natCast_mul,Nat.mul_assoc 2]
  exact Rat.natCast_le_natCast.mpr (overhead _ _ _)

def bill (m : Nat) : {d : Nat} → DataAt d → Nat
  | 0, _ => 0
  | d+1, .fork a b => ticket (width d m) (load a+load b) (load a) + bill m a + bill m b

/-- A deliberately loose finite limit on the integer argument of a price. -/
def ceiling (m : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => full (width d m) + 1 + ceiling m d + ceiling m d

theorem bill_le (m : Nat) (p : DataAt d) : bill m p ≤ ceiling m d := by
  induction p with
  | leaf => exact Nat.le_refl _
  | fork a b ha hb =>
    rw [bill,ceiling]
    exact Nat.add_le_add (Nat.add_le_add (ticket_le _ _ _) ha) hb

def factor (m : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => 2*(2*width d m+1)*factor m d*factor m d

theorem expense_add (s t : Nat) : expense (s+t) = expense s*expense t := by
  rw [expense,expense,expense,Nat.pow_add,Rat.natCast_mul]

theorem chance_nn (m : Nat) (p : DataAt d) : 0 ≤ chance m p := by
  induction p with
  | leaf => rw [chance]; decide
  | fork _ _ ha hb => rw [chance]; exact rat_mul_nonneg (transition_nn _ _ _) (rat_mul_nonneg ha hb)

theorem cap_mul {x y a b : Rat} (ha : x ≤ a) (hb : y ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y ≤ a*b :=
  Rat.le_trans (rat_mul_le_mul_of_nonneg_right ha hy)
    (Rat.mul_le_mul_of_nonneg_left hb (Rat.le_trans hx ha))

theorem bill_cap (m : Nat) (p : DataAt d) : expense (bill m p)*chance m p ≤ (factor m d:Rat) := by
  induction p with
  | leaf => simp only [bill,chance,factor,expense]; decide +kernel
  | @fork d a b ha hb =>
    rw [bill,chance,factor,expense_add,expense_add,Rat.natCast_mul,Rat.natCast_mul]
    have h := transition_cap (width d m) (load a+load b) (load a)
    have h₀ := rat_mul_nonneg (Rat.le_of_lt (expense_pos (bill m a))) (chance_nn m a)
    have h₁ := rat_mul_nonneg (Rat.le_of_lt (expense_pos (bill m b))) (chance_nn m b)
    have h₂ := rat_mul_nonneg (Rat.le_of_lt (expense_pos (ticket (width d m)
      (load a+load b) (load a)))) (transition_nn (width d m) (load a+load b) (load a))
    have h₃ := cap_mul (cap_mul h ha h₂ h₀) hb (rat_mul_nonneg h₂ h₀) h₁
    apply Rat.le_trans _ h₃; grind

end Profiles
end VariableTree
