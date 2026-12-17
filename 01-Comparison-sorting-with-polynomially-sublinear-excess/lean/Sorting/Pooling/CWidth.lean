module

public import Sorting.Pooling.CReserve

@[expose] public section

/-!
# From widths in area coordinates to the reserve
-/

namespace Sorting.Crown
open Tourney
open Finset

noncomputable section

variable {A B D : Band} {j d : ℕ}

/-- Bounds on a pair of child maxima. The final disjunction separates the
case in which the old maximum already had a short projection. -/
structure Retention (A B D : Band) (j d : ℕ) : Prop where
  bx : B.hi^size j ≤ A.hi^size j
  dy : D.hi^size j ≤ A.hi^size j
  xu : A.hi^size j ≤ (25:ℝ)^d * B.hi^size j
  wy : A.hi^size j ≤ inflation j d * D.vol j
  wx : A.hi^size j ≤ inflation j d * B.vol j ∨
    (A.vol j ≤ (25:ℝ)^d * B.vol j ∧ A.hi^size j ≤ 2*A.lo^size j)

theorem width_bound (hb : B.hi ≤ A.hi) (h : A.hi^size j ≤ inflation j d * B.vol j) :
    A.hi/B.len ≤ (size j:ℝ)*inflation j d := by
  rw [div_le_iff₀ B.lp]
  apply (mul_le_mul_iff_of_pos_right (pow_pos A.hp (size j))).mp
  have h₁ : A.hi*B.vol j ≤ (size j:ℝ)*B.len*A.hi^size j :=
    pow_gap_scaled B.nnlo B.proper hb (size_pos _)
  linarith only [mul_le_mul_of_nonneg_left h A.hp.le,
    mul_le_mul_of_nonneg_left h₁ (inf_pos j d).le]

theorem carried_bound (hb : B.hi ≤ A.hi)
    (h : A.vol j ≤ (25:ℝ)^d * B.vol j) (hl : A.hi^size j ≤ 2*A.lo^size j) :
    A.len/B.len ≤ 2*25^d := by
  have ha : (size j : ℝ)*A.len*A.lo^size j ≤ A.hi*A.vol j :=
    (pow_gap A.nnlo A.proper.le _).1
  have hb' : A.hi*B.vol j ≤ (size j:ℝ)*B.len*A.hi^size j :=
    pow_gap_scaled B.nnlo B.proper hb (size_pos _)
  have hp := (Nat.cast_pos (α := ℝ)).mpr (size_pos j)
  have he : A.len/B.len ≤ 2*25^d := by
    rw [div_le_iff₀ B.lp]
    apply (mul_le_mul_iff_of_pos_right (mul_pos hp (pow_pos A.hp (size j)))).mp
    have hu := mul_le_mul_of_nonneg_left hl (mul_pos hp A.lp).le
    have hs := mul_le_mul_of_nonneg_left h A.hp.le
    have hw := mul_le_mul_of_nonneg_left hb' (show (0:ℝ) ≤ 25^d by positivity)
    linarith only [ha,hu,hs,hw]
  exact he


open Pooling (work work_nn work_zero)
variable {L x y z : ℝ}

def U (A : Band) (L : ℝ) := factor L eta A.hi
def V (A : Band) (L : ℝ) := factor L eta A.len
def bank (A : Band) (j : ℕ) (L : ℝ) := budget j (U A L) (V A L)
def speed (A : Band) (j : ℕ) (L : ℝ) := spike j (U A L) (V A L)

theorem U_p (A : Band) (hL : 0 < L) : 0 < U A L := factor_pos hL A.hp _
theorem V_p (A : Band) (hL : 0 < L) : 0 < V A L := factor_pos hL A.lp _
theorem speed_nn (A : Band) (j : ℕ) (hL : 0 < L) : 0 ≤ speed A j L :=
  spike_nn (U_p A hL).le (V_p A hL).le

theorem factor_via (hL : 0 < L) (hx : 0 < x) (hy : 0 < y) (h : (x/y)^eta ≤ z) :
    factor L eta y ≤ factor L eta x * z := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h (factor_pos hL hx _).le)
  rw [factor,factor,← Real.mul_rpow (div_pos hL hx).le (div_pos hx hy).le]
  rw [div_mul_div_cancel₀ hx.ne']

theorem cap_bound (hL : 0 < L) (h : A.hi^size j ≤ inflation j d * B.hi^size j) :
    U B L ≤ U A L * (capUp j*(1+capCost j*work d)) := by
  apply factor_via hL A.hp B.hp
  have he : (A.hi/B.hi) ^ size j ≤ inflation j d := by
    rw [div_pow,div_le_iff₀ (pow_pos B.hp _)]
    exact h
  have hu := Real.rpow_le_rpow (pow_pos (div_pos A.hp B.hp) _).le he
    (div_nonneg eta_pos.le (Nat.cast_nonneg (size j)))
  have hs := Nat.cast_pos (α := ℝ) |>.mpr (size_pos j)
  rw [← Real.rpow_natCast_mul (div_pos A.hp B.hp).le, mul_div_cancel₀ _ hs.ne'] at hu
  exact hu.trans (raise j d)

theorem span_bound (hL : 0 < L) (hb : B.hi ≤ A.hi) (h : A.hi^size j ≤ inflation j d * B.vol j) :
    V B L ≤ U A L * (spanUp j * (1+spanCost*work d)) :=
  factor_via hL A.hp B.lp ((Real.rpow_le_rpow (div_pos A.hp B.lp).le
    (width_bound hb h) eta_pos.le).trans (widen j d))

theorem pass_bound (hL : 0 < L) (hb : B.hi ≤ A.hi)
    (h : A.vol j ≤ (25:ℝ)^d * B.vol j) (hl : A.hi^size j ≤ 2*A.lo^size j) :
    V B L ≤ V A L * (passUp*(1+spanCost*work d)) :=
  factor_via hL A.lp B.lp ((Real.rpow_le_rpow (div_pos A.lp B.lp).le
    (carried_bound hb h hl) eta_pos.le).trans (pass d))



theorem cap_vol (hL : 0 < L) (h : A.hi^size j ≤ inflation j d * B.vol j) :
    U B L ≤ U A L * (capUp j*(1+capCost j*work d)) :=
  cap_bound hL (h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg B.nnlo _))
    (inf_pos j d).le))

theorem Retention.charge (h : Retention A B D j d) (hL : 0 < L) :
    bank B j L + bank D j L ≤ bank A (j+1) L + speed A j L * (work d - 9) := by
  have hx := (pow_le_pow_iff_left₀ B.hp.le A.hp.le (size_pos j).ne').mp h.bx
  have hy := (pow_le_pow_iff_left₀ D.hp.le A.hp.le (size_pos j).ne').mp h.dy
  have hu := (U_p A hL).le
  have hv := (V_p A hL).le
  have h₁ := cap_bound hL (h.xu.trans (mul_le_mul_of_nonneg_right (inf_large j d)
    (pow_pos B.hp _).le))
  have h₂ := cap_vol hL h.wy
  have h₃ := span_bound hL hy h.wy
  have h₄ : V B L ≤ U A L * (spanUp j * (1+spanCost*work d)) +
      V A L * (passUp*(1+spanCost*work d)) := by
    have := work_nn d
    have := spanCost_p
    rcases h.wx with h'|⟨h',h''⟩
    · have := passUp_p
      exact (span_bound hL hx h').trans (le_add_of_nonneg_right (by positivity))
    · have := spanUp_p j
      exact (pass_bound hL hx h' h'').trans (le_add_of_nonneg_left (by positivity))
  have hc := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (cWeight_p j).le
  have hw := mul_le_mul_of_nonneg_left (add_le_add h₄ h₃) (wWeight_p j).le
  have he := amortize j hu hv
  unfold bank speed budget
  unfold ordinary spike budget at he
  unfold spike
  linarith only [hc,hw,he]

theorem initial (hL : 0 < L) (hu : B.hi ≤ L) (h : L^size j ≤ inflation j 0 * B.vol j) :
    bank B j L ≤ 300*(size j:ℝ) := by
  let A : Band := ⟨⟨0,L,hL⟩,le_rfl⟩
  have ha : A.hi^size j ≤ inflation j 0 * B.vol j := h
  have hv := cap_vol hL ha
  have hw := span_bound hL (show B.hi ≤ A.hi from hu) ha
  have h₁ : U A L = 1 := by
    change (L/L)^eta = 1
    rw [div_self hL.ne',Real.one_rpow]
  rw [h₁,one_mul,work_zero,mul_zero,add_zero,mul_one] at hv hw
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hv (cWeight_p _).le)
    (mul_le_mul_of_nonneg_left hw (wWeight_p _).le)) (first_le j)

theorem bank_zero (A : Band) (hL : 0 < L) : V A L ≤ bank A 0 L := by
  rw [bank,budget,wWeight,pow_zero,one_mul]
  exact le_add_of_nonneg_left (mul_nonneg (cWeight_p _).le (U_p A hL).le)


end
end Sorting.Crown
