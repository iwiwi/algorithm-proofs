module

public import Convolution.Rate.Clip

@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 70000

/-! The per-mask budget is the total budget divided by the reciprocal
hit probability. Choose s so the dense term times 2^s uses between half
and all of this budget. The product bounds then pay for the three terms
divided by 2^s. -/

namespace MSSC

def top (t : Profile) := 4096*t.cushion*t.freq*280873494^t.n
def bottom (t : Profile) := t.count*100000000^t.n
def baseRate (t : Profile) := top t / bottom t + 1
def Profile.s (t : Profile) := (baseRate t / t.denseFee).log2
def Profile.address (t : Profile) (e : Nat) := e-t.s

theorem cover_lower (a : Nat) {b : Nat} (hb : b > 0) : a < b * (a/b+1) := by
  have := Nat.mod_add_div a b
  have := Nat.mod_lt a hb
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem base_pos (t : Profile) : 0 < baseRate t := Nat.succ_pos _

namespace Profile
variable (t : Profile)

theorem denominator : 0 < bottom t := Nat.mul_pos t.count_pos (Nat.pow_pos (by decide))
theorem dense_pos : 0 < t.denseFee :=
  Nat.mul_pos t.row_pos (Nat.pow_pos (by decide))

theorem base_lower : top t ≤ bottom t * baseRate t :=
  Nat.le_of_lt (cover_lower _ t.denominator)

theorem fit_one {a : Nat}
    (h : t.count*a*100000000^t.n ≤ t.cushion*t.freq*(4096*280873494^t.n)) :
    a ≤ baseRate t := by
  apply Nat.le_of_mul_le_mul_left _ t.denominator
  apply Nat.le_trans _ t.base_lower
  unfold top bottom
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

theorem front_full : 3^t.m * t.cyclicFee ≤ baseRate t := by
  apply t.fit_one
  rw [← Nat.mul_assoc]
  simpa only [Nat.mul_one] using (((t.draw 73 27).mul t.front_fee).mul t.cycle_fee).certified (front_strict t.band)

theorem front_le : front t.m t.d ≤ baseRate t :=
  t.front_full

theorem cube_base : 2^t.n ≤ baseRate t := by
  rw [← t.dim,Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)) t.front_le

theorem low : 2^t.m * 2^t.d * 2^t.k ≤ baseRate t := by
  apply t.fit_one
  have h := (((t.draw 70 30).mul t.low_fee).mul t.cycle_fee).certified (low_strict t.band)
  simp only [Nat.mul_one,cyclicFee] at h
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h

theorem fixed : 2^t.m * (binom t.d t.k * 2^t.k) * 2^t.k ≤ baseRate t := by
  apply t.fit_one
  simpa only [Nat.mul_one] using ((t.draw 67 33).mul (t.fixed_fee 28 72)).certified (fixed_strict t.band)

theorem dense_le : t.denseFee ≤ baseRate t := by
  have h : t.rowCount ≤ 3^t.m := by simpa [rowCount] using binom_term t.m 2 1 t.B
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) t.front_full

theorem dense : t.rowCount * 2^t.d * 2^t.s ≤ baseRate t := by
  have h : 0 < baseRate t / t.denseFee :=
    (Nat.le_div_iff_mul_le t.dense_pos).mpr (by simpa using t.dense_le)
  apply Nat.le_trans _ (Nat.div_mul_le_self (baseRate t) t.denseFee)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt h)))
  exact Nat.le_of_eq (by unfold denseFee cyclicFee s; ac_rfl)

theorem save_low : baseRate t ≤ t.denseFee * (2^t.s*2) := by
  apply Nat.le_trans (Nat.le_of_lt (cover_lower _ t.dense_pos))
  rw [← Nat.pow_succ]
  exact Nat.mul_le_mul_left _ Nat.lt_log2_self

theorem fit_pair {a b : Nat}
    (h : (t.count*t.count)*t.denseFee*a*(100000000*100000000)^t.n ≤
      (t.cushion*t.freq)*(t.cushion*t.freq)*b*(4096*(280873494*280873494)^t.n)) :
    a ≤ baseRate t*2^t.s*b := by
  rw [Nat.mul_pow 100000000,Nat.mul_pow 280873494] at h
  have hh := Nat.mul_le_mul_right b (Nat.mul_le_mul t.base_lower t.base_lower)
  have he := Nat.mul_le_mul (by decide : 2*4096 ≤ 4096*4096) (Nat.le_refl
    (t.cushion*t.freq*(t.cushion*t.freq)*b*(280873494^t.n*280873494^t.n)))
  have h₂ : 2*t.denseFee*a ≤ baseRate t*baseRate t*b := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos t.denominator t.denominator)
    apply Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul_left 2 h) ?_)
    · unfold bottom; ac_rfl
    apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans he ?_)
    apply Nat.le_trans _ (Nat.le_trans hh (Nat.le_of_eq (by ac_rfl)))
    exact Nat.le_of_eq (by unfold top; ac_rfl)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) t.dense_pos)
  apply Nat.le_trans h₂
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ t.save_low))
  exact Nat.le_of_eq (by ac_rfl)

theorem right :
    5^t.m * 2^t.d * t.choices ≤ baseRate t * 2^t.s * 2^t.m := by
  apply t.fit_pair
  have h := (t.draw 7 3).mul (t.draw 7 3)
  have he := (((h.mul (t.dense_fee 1 1)).mul t.side_fee).mul (t.rank_fee 1 1)).certified (right_strict t.band)
  simp only [Nat.mul_one] at he
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) he

theorem left :
    t.bias.leftFactors.gross^t.m * t.suffixCount * t.choices ≤
      baseRate t * 2^t.s * t.scale t.bias.leftFactors := by
  apply t.fit_pair
  let p := t.band.leftPrices
  have h := (t.draw p.m p.d).mul (t.draw p.m p.d)
  have he := ((((h.mul (t.dense_fee p.u p.b)).mul (t.factor_fee t.bias.leftFactors)).mul
    (t.suffix_fee p.x p.y p.z)).mul (t.rank_fee p.k p.v)).certified (left_strict t.band)
  simp only [Nat.mul_one] at he
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) he

theorem phase :
    t.bias.moveFactors.gross^t.m * t.suffixCount ≤
      baseRate t * 2^t.s * t.scale t.bias.moveFactors := by
  apply t.fit_pair
  let p := t.band.movingPrices
  have h := (t.draw p.m p.d).mul (t.draw p.m p.d)
  have he := (((h.mul (t.dense_fee p.u p.b)).mul (t.factor_fee t.bias.moveFactors)).mul
    (t.suffix_fee p.x p.y p.z)).certified (moving_strict t.band)
  simp only [Nat.mul_one] at he
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) he

end Profile
end MSSC
