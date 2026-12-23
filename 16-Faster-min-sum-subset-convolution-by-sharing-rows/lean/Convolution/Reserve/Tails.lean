module

public import Convolution.Reserve.Price
public import Convolution.Reserve.Loops

@[expose] public section
set_option autoImplicit false

/-! Count all assignments with any chosen color of small or large rank.
The scale of the weight on that color is twice the reference rank.
The other two colors get the same weight. -/

namespace MSSC.Reserve

variable {a b u v n k : Nat}

def TailCheck (a b u v : Nat) : Prop :=
  0 < a ∧ 0 < b ∧ (2*(a+b)*v)^(a+b) < (2*a*u)^a*(b*u)^b

instance (a b u v : Nat) : Decidable (TailCheck a b u v) := by
  unfold TailCheck; infer_instance

theorem tail_bound (check : TailCheck a b u v) (hk : k ≤ n)
    (h : ((a+b)*k ≤ a*n ∧ 2*a ≤ b) ∨ (a*n ≤ (a+b)*k ∧ b ≤ 2*a)) :
    binom n k*2^(n-k)*v^n ≤ u^n := by
  obtain ⟨ha,hb,hc⟩ := check
  have e : a*n+b*n=(a+b)*k+(a+b)*(n-k) := by
    rw [← Nat.add_mul,← Nat.mul_add,Nat.add_sub_of_le hk]
  have r : (2*a*u)^(a*n)*(b*u)^(b*n) ≤ (2*a*u)^((a+b)*k)*(b*u)^((a+b)*(n-k)) := by
    rcases h with ⟨h,g⟩|⟨h,g⟩
    · rw [Nat.mul_comm,Nat.mul_comm ((2*a*u)^((a+b)*k))]
      exact shiftPowers (by omega) (by omega) (Nat.mul_le_mul_right _ g)
    · exact shiftPowers e h (Nat.mul_le_mul_right _ g)
  have t := Nat.pow_le_pow_left (Nat.le_of_lt hc) n
  rw [Nat.mul_pow _ _ n,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (a+b) n,
    Nat.pow_mul] at t
  have w : (2*(a+b)*v)^n ≤ u^n * ((2*a)^k*b^(n-k)) := by
    apply (Nat.pow_le_pow_iff_left (show a+b ≠ 0 by omega)).mp
    apply Nat.le_trans t
    apply Nat.le_trans r
    rw [Nat.mul_comm (a+b),Nat.mul_comm (a+b),Nat.pow_mul,Nat.pow_mul (b*u)]
    rw [← Nat.mul_pow]
    apply Nat.pow_le_pow_left
    simp only [Nat.mul_pow]
    exact Nat.le_of_eq (by
      rw [show u^n=u^k*u^(n-k) by rw [← Nat.pow_add,Nat.add_sub_of_le hk]]
      ac_rfl)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*a)^k*b^(n-k) from
    Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (by decide) ha)) (Nat.pow_pos hb))
  apply Nat.le_trans _ w
  have e' := Nat.mul_le_mul_left (2^n) (binom_term n b a k)
  rw [Nat.add_comm b,← Nat.mul_pow] at e'
  rw [Nat.mul_pow _ v]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ e')
  rw [Nat.mul_pow 2 a k,show 2^n=2^k*2^(n-k) by rw [← Nat.pow_add,Nat.add_sub_of_le hk]]
  exact Nat.le_of_eq (by ac_rfl)

theorem ways_top (i j k : Nat) : ways i j k ≤ binom (i+j+k) k * 2^(i+j+k-k) := by
  rw [ways_last,Nat.add_sub_cancel]
  exact Nat.mul_le_mul_left _ (binom_le ..)

theorem small_check : TailCheck 19 81 2851700 1000000 := by decide +kernel
theorem large_check : TailCheck 61 64 2851700 1000000 := by decide +kernel
theorem rare_check : TailCheck 197 803 2865700 1000000 := by decide +kernel
theorem low_check : TailCheck 49 151 2944978 1000000 := by decide +kernel
theorem adjacent_check : TailCheck 1669 3331 2999999 1000000 := by decide +kernel
theorem middle_check : TailCheck 1677 3323 2999972 1000000 := by decide +kernel
theorem near_check : TailCheck 1683 3317 2999929 1000000 := by decide +kernel
theorem upper_check : TailCheck 213 412 2999626 1000000 := by decide +kernel
theorem high_check : TailCheck 177 323 2997147 1000000 := by decide +kernel
theorem higher_check : TailCheck 193 307 2981772 1000000 := by decide +kernel
theorem last_check : TailCheck 23 27 2898645 1000000 := by decide +kernel

def passWork (n : Nat) := (gear n+1)*2^n

theorem work_min (n : Nat) : 2^n ≤ passWork n :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem pass_lower (n : Nat) : 2706927^n ≤ 2000000^n*passes n :=
  Nat.le_of_lt (cover_lower _ (Nat.pow_pos (by decide)))

theorem pass_upper (n : Nat) : passes n ≤ 2^n+1 := by
  apply Nat.succ_le_succ
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2000000^n from Nat.pow_pos (by decide))
  rw [← Nat.mul_pow]
  exact Nat.le_trans (Nat.div_mul_le_self ..) (Nat.pow_le_pow_left (by decide) _)

theorem direct_lower (n : Nat) :
    2851700^n ≤ passWork n * passes n * 1000000^n := by
  have g : 1053514^n ≤ 1000000^n*(gear n+1) := Nat.le_of_lt (cover_lower _ (Nat.pow_pos (by decide)))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2000000*1000000)^n from Nat.pow_pos (by decide))
  rw [← Nat.mul_pow]
  apply Nat.le_trans (Nat.pow_le_pow_left
    (by decide : 2851700*(2000000*1000000) ≤ 2706927*1053514*2*1000000) n)
  simp only [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (pass_lower n) g)))
  unfold passWork
  exact Nat.le_of_eq (by ac_rfl)

theorem quotient_bound {a b : Nat} (h : b ≤ a) :
    (a/b+2)*b ≤ 3*a := by
  rw [Nat.add_mul]
  have := Nat.div_mul_le_self a b
  omega

theorem pass_le (n : Nat) :
    (passes n+1)*passWork n ≤ 6*(passRate n+1) := by
  have p : (passes n+1)*2000000^n ≤ 3*2706927^n := quotient_bound (Nat.pow_le_pow_left (by decide) _)
  have g : (gear n+1)*1000000^n ≤ 2*1053514^n := by
    rw [gear,Nat.succ_mul]
    have := Nat.div_mul_le_self (1053514^n) (1000000^n)
    have := Nat.pow_le_pow_left (by decide : 1000000 ≤ 1053514) n
    omega
  have h : 2851786^n ≤ 1000000^n*(passRate n+1) :=
    Nat.le_of_lt (cover_lower _ (Nat.pow_pos (by decide)))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 1000000^n*((2000000*1000000)^n) from
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  calc
    _ = (passes n+1)*2000000^n * ((gear n+1)*1000000^n) * 2^n * 1000000^n := by
      rw [Nat.mul_pow,passWork]; ac_rfl
    _ ≤ 3*2706927^n*(2*1053514^n)*2^n*1000000^n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul p g))
    _ = 6 * (2706927*1053514*2*1000000)^n := by
      simp only [Nat.mul_pow,show 6=3*2 by decide]; ac_rfl
    _ ≤ 6 * (2851786*(2000000*1000000))^n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ _ := by
      rw [Nat.mul_pow]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))
      exact Nat.le_of_eq (by ac_rfl)

theorem thin {i j k n : Nat} (he : i+j+k=n) (hr : 100*k ≤ 19*n ∨ 61*n ≤ 125*k) :
    ways i j k ≤ passWork n*passes n := by
  have et := ways_top i j k
  rw [he] at et
  apply Nat.le_trans et
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 1000000^n from Nat.pow_pos (by decide))
  apply Nat.le_trans _ (direct_lower n)
  rcases hr with h|h
  · exact tail_bound small_check (by omega) (.inl ⟨h,by decide⟩)
  · exact tail_bound large_check (by omega) (.inr ⟨h,by decide⟩)

end MSSC.Reserve
