module

public import Lift.RootPay

/-! # The exposed test in logarithmic form -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

variable {R d m j t : Nat}

theorem total_bits (hr : 1≤R) (he : m=bottom R) (k : Nat) :
    size m k * (expense (32*R) * expense (depthBill R k)) ≤ expense (191*R*2^k) := by
  have hm : m≤2^(38*R) := side_width (d:=0) he (by omega)
  have hx : size m k ≤ expense (39*R*2^k) := by
    rw [size,expense,Rat.natCast_le_natCast,Nat.pow_mul]
    exact Nat.pow_le_pow_left (count_bit hr hm) _
  have hd := rat_mul_le_mul_of_nonneg_right hx
    (Rat.le_of_lt (rat_mul_pos (expense_pos (32*R)) (expense_pos (depthBill R k))))
  apply Rat.le_trans hd
  rw [← expense_add,← expense_add]
  apply expense_le
  have ha := Nat.pow_pos (a:=2) (n:=k) (by decide)
  have hb := Nat.mul_le_mul_left (120*R) (Nat.sub_le (2^k) 1)
  have hc := Nat.le_mul_of_pos_right R ha
  rw [Nat.mul_assoc,Nat.mul_assoc] at hb
  unfold depthBill; rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc 191]
  omega

theorem test_ok {p : DataAt j} {D : Nat} (ht : Test scalar D m d p t) :
    feasible d m p := by
  apply Classical.byContradiction;intro hf
  unfold Test scalar at ht
  rw [ite_eq_right hf,Rat.mul_zero,Rat.mul_zero,Rat.mul_zero] at ht
  have := expense_pos t; grind

theorem test_exp (hr : 1≤R) (he : m=bottom R) (hd : d+j+1≤32*R) (hj : j≤2)
    {p q : DataAt j} (ht : Test scalar (32*R) m d (.fork p q) t) :
    let n := width (d+j+1) m
    let Z := load q-load p
    expense t ≤ expense (191*R*2^(d+j+1)) * expH n (load p+load q) *
      ((expense Z)⁻¹*(rawLo d m Z p * rawHi d m Z q)) := by
  have hok := test_ok ht
  have hx := feasible_bound hok
  obtain ⟨hp,hq,hl⟩ := hok
  have hm := feasible_bound hq
  have hl₀ := (low_cost (Z:=load q-load p) hp (Nat.sub_le_sub_right hm _)).1
  have hh₀ := (high_cost (Z:=load q-load p) hq (Nat.sub_le _ _)).1
  have hh := Rat.le_of_lt (rat_mul_pos (Rat.inv_pos.mpr (expense_pos (load q-load p)))
    (rat_mul_pos hl₀ hh₀))
  have h₀ := exposed_bound hr he hd hp hq
  have hn := rat_mul_nonneg (inflated_nn d m (.fork p q))
    (rat_mul_nonneg (transition_nn (width (d+j) m) (load p+load q) (load p))
      (rat_mul_nonneg (charge_sign d m p) (charge_sign d m q)))
  have hz := Rat.le_of_lt (rat_mul_pos (size_pos m (d+j+1)) (expense_pos (32*R)))
  have h₁ := Rat.mul_le_mul_of_nonneg_left h₀ hz
  rw [Rat.mul_assoc,Rat.mul_assoc] at h₁
  have h₂ := Rat.le_trans h₁ (total_bits hr he (d+j+1))
  have h₃ := cap_mul h₂ (choose_le_expH hx)
    (rat_mul_nonneg (Rat.le_of_lt (size_pos _ _)) (rat_mul_nonneg
      (Rat.le_of_lt (expense_pos _)) hn)) (rat_natCast_nonneg _)
  have h₄ := rat_mul_le_mul_of_nonneg_right h₃ hh
  apply Rat.le_trans _ h₄
  unfold Test scalar at ht
  rw [ite_eq_left (show feasible d m (.fork p q) from ⟨hp,hq,hl⟩),gain_eq hj] at ht
  apply Rat.le_trans ht
  simp only [Nat.add_succ,load]
  grind

theorem ln_expense (t : Nat) : ln (expense t) = ofRat t * ln 2 := by
  rw [expense,Rat.natCast_pow,Rat.natCast_ofNat,ln_pow (by decide +kernel),scale_eq]


def eta (R : Nat) := (expense (3*R))⁻¹
theorem eta_pos (R : Nat) : 0<eta R := Rat.inv_pos.mpr (expense_pos _)

theorem bit_cost (hr : 512≤R) (he : m=bottom R) (k : Nat) :
    ofRat ((191*R*2^k:Nat):Rat) * ln 2 ≤ ofRat (width k m) * ofRat (eta R) := by
  have hh : ln 2 ≤ ofRat 1 := by
    apply le_trans (ln_le_sub_one (by decide +kernel))
    exact ofRat_le_ofRat.mpr (by decide +kernel)
  apply le_trans (mul_le_left hh (embed_nn (rat_natCast_nonneg _)))
  rw [← embed_mul,Rat.mul_one,← embed_mul,ofRat_le_ofRat]
  have hb : 191*R ≤ 2^(3*R) := by
    have hc : 191 ≤ 2^(2*R) := Nat.le_trans (show 191≤2^8 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show 3*R=2*R+R by omega,Nat.pow_add]
    exact Nat.mul_le_mul hc (Nat.le_of_lt Nat.lt_two_pow_self)
  have hm : 191*R*2^k*2^(3*R) ≤ width k m := by
    rw [width_eq,he,bottom,show 6*R=3*R+3*R by omega,Nat.pow_add,
        Nat.mul_comm (191*R),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
  rw [eta,← Rat.div_def,rat_le_div_iff (expense_pos _),expense,← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr hm

theorem log_floor {M k i : Nat} (h : Legal M k i) (hm : 0<M) :
    ofRat ((2*M:Nat):Rat) * IRat (fraction k (2*M)) (fraction (k-2*i) (2*M)) ≤
      ofRat (ticket M k i) * ln 2 := by
  have hc := ln_mono (expCost_pos _ _ _) (ticket_floor h)
  rw [ln_expCost hm h.left h.right, ln_expense,scale_eq] at hc
  exact hc

theorem test_log (hr : 512≤R) (he : m=bottom R) (hd : d+j+1≤32*R) (hj : j≤2)
    {p q : DataAt j} (ht : Test scalar (32*R) m d (.fork p q) t) :
    let M := width (d+j) m
    let n := 2*M
    let Z := load q-load p
    let z₀ := zed (M-load p) Z
    let z₁ := zed (load q) Z
    ofRat t * ln 2 + lowCost M z₀ (stat p) + highCost M z₁ (stat q) ≤
    ofRat n * (HRat (fraction (load p+load q) n) + ofRat (eta R)) - ofRat Z * ln 2 +
    ofRat ((Z:Rat)*(2-z₀-z₁)/128) := by
  have hf := test_ok ht
  have hv : load p+load q ≤ width (d+j+1) m := feasible_bound hf
  have hw : 0 < m := by rw [he,bottom];exact Nat.pow_pos (by decide)
  let Z := load q-load p
  have hz : Z ≤ width (d+j) m-load p := Nat.sub_le_sub_right (feasible_bound hf.2.1) _
  obtain ⟨ha,ha'⟩ := low_cost hf.1 hz
  obtain ⟨hb,hb'⟩ := high_cost (Z:=Z) hf.2.1 (Nat.sub_le _ _)
  have hc := expense_pos (191*R*2^(d+j+1))
  have hu := expH_pos (width (d+j+1) m) (load p+load q)
  have hz' := expense_pos Z
  have ht' := ln_mono (expense_pos _) (test_exp (by omega) he hd hj ht)
  rw [ln_mul (rat_mul_pos hc hu) (rat_mul_pos (Rat.inv_pos.mpr hz') (rat_mul_pos ha hb)),
    ln_mul hc hu,ln_mul (Rat.inv_pos.mpr hz') (rat_mul_pos ha hb),ln_mul ha hb,ln_inv hz',
    ln_expense,ln_expense,ln_expense,ln_expH (width_pos hw) hv,scale_eq] at ht'
  have hη := bit_cost hr he (d+j+1)
  have eq : ∀ x y : Rat, ofRat ((Z:Rat)*(2-x-y)/128) =
       ofRat ((Z:Rat)*(1-x)/128)+ofRat ((Z:Rat)*(1-y)/128) := by
    intro x y; rw [← ofRat_add]; congr 1; grind
  dsimp only
  rw [eq]
  simp only [width] at hη ht'
  unfold fraction
  grind

end VariableTree.Analysis
