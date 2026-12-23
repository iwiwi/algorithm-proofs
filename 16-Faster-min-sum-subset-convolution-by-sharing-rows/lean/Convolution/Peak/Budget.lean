module

public import Convolution.Peak.Charges

@[expose] public section
set_option autoImplicit false

/-! The peak of a streamed split, including both nested searches. -/

namespace MSSC

theorem cube_peak (n : Nat) : 2^n ≤ peakRate n := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem peak_positive (n : Nat) : 0 < peakRate n :=
  Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (cube_peak n)

theorem peak_rate (n : Nat) : peakRate n ≤ rate n :=
  Nat.div_le_div_right (Nat.pow_le_pow_left (by decide) _)

theorem peak_small {I : Type} {n d : I → Nat} (h : Poly n d) : Small n (fun i => peakRate (d i)) :=
  ((Small.const 257998897).pow h).le fun _ => Nat.div_le_self _ _

theorem pace_lower (n : Nat) : rate n+1 ≤ (pace n+1)*peakRate n := by
  rw [Nat.mul_comm]
  exact cover_lower _ (peak_positive n)

theorem pace_upper (n : Nat) : (pace n+1)*(peakRate n+1) ≤ 4*rate n := by
  have h : pace n*peakRate n ≤ rate n := Nat.div_mul_le_self ..
  have ht := Nat.le_trans (Nat.le_mul_of_pos_right _ (peak_positive n)) h
  have := peak_rate n
  have := peak_positive n
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

namespace Profile
open Peak
variable (t : Profile)

theorem scans_peak : 4^span t.capacity * 257998894^t.n ≤ 257998897^t.n := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 280873494^t.n from Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm,← Nat.mul_assoc,Nat.mul_comm (280873494^t.n)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ t.scan_cost)
  rw [← Nat.mul_pow,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem bound_piece {a : Nat} (ha : a*100000000^t.n ≤ 4096*257998894^t.n) :
    4^span t.capacity * a ≤ 4096*(peakRate t.n + 1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 100000000^t.n from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc,Nat.mul_assoc, Nat.mul_comm (peakRate t.n+1)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ ha)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_trans t.scans_peak
    (Nat.le_of_lt (cover_lower _ (Nat.pow_pos (by decide)))))

theorem prefix_peak :
    4^span t.capacity * 3^t.m ≤ 4096*(peakRate t.n+1) := by
  apply t.bound_piece
  simpa using t.front_fee.certified (prefix_strict t.band)

theorem bits_peak :
    4^span t.capacity * (2^t.m*2^t.d*2^t.k) ≤ 4096*(peakRate t.n+1) := by
  apply t.bound_piece
  have h := (t.low_fee.mul t.cycle_fee).certified (code_strict t.band)
  simp only [Nat.one_mul,cyclicFee] at h
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h

theorem leader_fee : Charge t (2^t.k) 1 leaderPrice := by
  simp [Charge,leaderPrice,Six.cost,Six.block,k,Nat.pow_add]

theorem offer_fee (u v : Nat) : Charge t (binom t.d t.y) 1 (offerPrice u v) := by
  have h := binom_parts (show t.x+t.z+t.y=t.d by unfold d k; omega) u v
  simp only [Charge,offerPrice,Six.block_cost]
  simp only [Six.cost,Nat.one_pow,Nat.one_mul,Nat.mul_one]
  rw [Nat.pow_add u] at h
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h

theorem reading_fee (a b c q z : Nat) :
    Charge t (binom t.m t.p * binom t.p t.A * binom t.d t.k) 1 (readingPrice a b c q z) := by
  have h₁ := binom_parts (show t.C+t.p=t.m by unfold m; omega) c (a+b)
  have h₂ := binom_parts (show t.B+t.A=t.p by unfold p; omega) b a
  have h₃ := binom_parts (show t.z+t.k=t.d by unfold d; omega) z q
  rw [Nat.add_comm b a] at h₂
  rw [Nat.add_comm c] at h₁
  rw [Nat.add_comm z,show q^t.k=q^t.x*q^t.y from Nat.pow_add ..] at h₃
  simp only [Charge,readingPrice,Six.block_cost,Nat.one_mul]
  apply Nat.le_trans _ (Nat.mul_le_mul h₁ h₃)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂)))
  exact Nat.le_of_eq (by unfold Six.cost; ac_rfl)

theorem rows_peak :
    4^span t.capacity * t.spec.stock ≤ 4096*(peakRate t.n+1) := by
  apply t.bound_piece
  have h₁ := ((t.rows_fee 1 1).mul t.leader_fee).certified (leader_strict t.band)
  have h₂ := ((t.rows_fee 11 9).mul (t.offer_fee 31 19)).certified (offer_strict t.band)
  have h₃ := (t.reading_fee ..).certified (reading_strict t.band)
  simp only [Nat.one_mul] at h₁ h₂ h₃
  have hf : t.spec.filtered * binom t.d t.k * 100000000^t.n ≤ 4096*257998894^t.n :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.min_le_right ..))) h₃
  simp only [SplitPlan.stock,Nat.max_def]
  repeat' split
  all_goals first | exact h₁ | exact h₂ | exact hf

theorem parts_peak :
    4^span t.capacity * 3^t.d ≤ 4096*(peakRate t.n+1) := by
  apply t.bound_piece
  have hc : Charge t (3^t.d) 1 partsPrice := by
    simp [Charge,partsPrice,Six.block_cost]
  simpa using hc.certified (suffix_strict t.band)

theorem rate_product :
    4^span t.capacity * baseRate t = chartRate t := by
  rw [chartRate,middle,factor,← Nat.mul_assoc,← Nat.mul_pow]

theorem split_peak :
    4^span t.capacity * (baseRate t / (t.spec.boost+1)) ≤ peakRate t.n := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos t.spec.boost)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
  rw [t.rate_product]
  exact Nat.le_of_lt (cover_lower _ (peak_positive _))

theorem chart_peak : t.spec.endRoom ≤ 20481*(peakRate t.n+1) := by
  change 2^span t.capacity * (2^span t.capacity *
    (3^t.m + 2^t.m*2^t.d*2^t.k + t.spec.stock + 3^t.d +
      (baseRate t / (t.spec.boost+1) + 1))) ≤ _
  rw [← Nat.mul_assoc,← Nat.mul_pow,show 2*2 = 4 by decide]
  simp only [Nat.mul_add,Nat.mul_one]
  have h := t.prefix_peak
  have := t.bits_peak
  have := t.rows_peak
  have := t.parts_peak
  have := t.split_peak
  have := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) h
  omega

end Profile
end MSSC
