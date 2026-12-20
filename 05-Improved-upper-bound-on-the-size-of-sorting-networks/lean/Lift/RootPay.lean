module

public import Lift.Charge

/-! # Removing exposed probabilities from the panel test -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

variable {R d m j : Nat}

def charges (d m : Nat) : {j : Nat} → DataAt j → Rat
  | 0, _ => 1
  | j+1, .fork p q => ordinary (width (d+j) m) (load p+load q) (load p) *
      (charges d m p * charges d m q)

theorem charge_sign (d m : Nat) (p : DataAt j) : 0 ≤ charges d m p := by
  induction p with
  | leaf => rw [charges];decide
  | fork a b ha hb => exact rat_mul_nonneg (ordinary_nn _ _ _) (rat_mul_nonneg ha hb)

theorem inflated_join (d m : Nat) (p q : DataAt j) :
    inflated d m (.fork p q) = expense (ticket (width (d+j) m) (load p+load q) (load p)) *
      (inflated d m p * inflated d m q) := by
  simp only [inflated,bill,expense_add,width_shift,Nat.pow_succ,Nat.mul_two,power_sum]
  grind

theorem inflated_nn (d m : Nat) (p : DataAt j) : 0 ≤ inflated d m p :=
  rat_mul_nonneg (Rat.le_of_lt (expense_pos _)) (Rat.pow_nonneg (rat_natCast_nonneg _))

theorem charges_bound (hr : 1≤R) (he : m=bottom R) (hd : d+j≤32*R)
    {p : DataAt j} (hp : feasible d m p) :
    inflated d m p * charges d m p ≤ expense (depthBill R (d+j)) := by
  induction p with
  | leaf =>
    rw [charges,Rat.mul_one,inflated,bill,show expense 0=1 by decide +kernel,
      Rat.one_mul,Nat.pow_zero,Rat.pow_one]
    exact Rat.natCast_le_natCast.mpr (factor_zero hr he hd)
  | @fork j p q ih₀ ih₁ =>
    have hw : 2*width (d+j) m ≤ 2^(38*R) := side_width he hd
    have hk : load p+load q ≤ 2*width (d+j) m := feasible_bound hp
    have ht := ordinary_cap hr hw hk (load p)
    have hn := rat_mul_nonneg (Rat.le_of_lt (expense_pos (ticket (width (d+j) m) (load p+load q) (load p))))
      (ordinary_nn (width (d+j) m) (load p+load q) (load p))
    have hl := ih₀ (by omega) hp.1
    have hh := ih₁ (by omega) hp.2.1
    have hL := rat_mul_nonneg (inflated_nn d m p) (charge_sign d m p)
    have hH := rat_mul_nonneg (inflated_nn d m q) (charge_sign d m q)
    have hs := cap_mul (cap_mul ht hl hn hL) hh (rat_mul_nonneg hn hL) hH
    rw [inflated_join,charges,Nat.add_succ,depth_step,expense_add,expense_add]
    apply Rat.le_trans _ hs;grind

theorem paid_eq {p : DataAt j} (hj : j ≤ 1) : paid d m p = charges d m p := by
  cases p with
  | leaf => rfl
  | @fork j a b =>
    obtain rfl : j = 0 := by omega
    rw [paid,charges,charges,charges,Rat.mul_one,Rat.mul_one]

theorem gain_eq {p q : DataAt j} (hj : j ≤ 2) :
    let Z := load q-load p
    gain d m (.fork p q) =
      (transition (width (d+j) m) (load p+load q) (load p) *
        (charges d m p * charges d m q)) *
        ((expense Z)⁻¹*(rawLo d m Z p * rawHi d m Z q)) := by
  match j,p,q with
  | 0, .leaf a, .leaf b =>
    simp only [gain,root,rawLo,rawHi,charges,Rat.mul_one]
    rfl
  | j+1, .fork a b, .fork c e =>
    have hl : j ≤ 1 := by omega
    simp only [gain,root,rawLo,rawHi,charges,lowSide,highSide,charge,paid_eq hl,load,
      Nat.add_succ,width]
    grind

theorem exposed_bound (hr : 1≤R) (he : m=bottom R) (hd : d+j+1≤32*R)
    {p q : DataAt j} (hp : feasible d m p) (hq : feasible d m q) :
    inflated d m (.fork p q) * (transition (width (d+j) m) (load p+load q) (load p) *
    (charges d m p * charges d m q)) ≤ expense (depthBill R (d+j+1)) := by
  have hw : 2*width (d+j) m ≤ 2^(38*R) := side_width he hd
  have hx := Nat.le_trans (split_bit hr hw)
    (Nat.pow_le_pow_right (j:=120*R) (by decide) (by omega))
  have ht := Rat.le_trans (transition_cap _ (load p+load q) (load p)) (Rat.natCast_le_natCast.mpr hx)
  have hn := rat_mul_nonneg (Rat.le_of_lt (expense_pos (ticket (width (d+j) m)
    (load p + load q) (load p)))) (transition_nn (width (d+j) m) (load p+load q) (load p))
  have hl := charges_bound hr he (by omega) hp
  have hh := charges_bound hr he (by omega) hq
  have hL := rat_mul_nonneg (inflated_nn d m p) (charge_sign d m p)
  have hH := rat_mul_nonneg (inflated_nn d m q) (charge_sign d m q)
  have hs := cap_mul (cap_mul ht hl hn hL) hh (rat_mul_nonneg hn hL) hH
  rw [inflated_join,depth_step,expense_add,expense_add]
  apply Rat.le_trans _ hs;grind

end VariableTree.Analysis
