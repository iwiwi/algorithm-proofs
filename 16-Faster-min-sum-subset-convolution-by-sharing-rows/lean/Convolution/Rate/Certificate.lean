module

public import Convolution.Rate.Budget

@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 4300000

/-!
Combine the number of copies, the per-copy budget and both searches.
The two search factors are each 2^floor(log2(K)/J), up to a polynomial.
Every comparison of fixed positive powers is checked by the kernel.
-/

namespace MSSC

theorem strict_rate {n : Nat} (h : 0 < n) :
    280873497^n * 10^n < 29^n * 100000000^n := by
  rw [← Nat.mul_pow,← Nat.mul_pow]
  exact Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt h)

/-- A constant number of prime extensions. -/
def steps : Nat := 4096 * 16384

def span (k : Nat) := k / steps

def factor (k : Nat) := 2^span k

def middle (x : Profile) := factor x.capacity * baseRate x
def chartRate (x : Profile) := factor x.capacity * middle x

theorem steps_pos : 0 < steps := by decide

theorem span_le (k : Nat) : span k ≤ k := Nat.div_le_self _ _

theorem blocks_fit {k i : Nat} (hi : i ≤ steps) : span k * i ≤ k :=
  Nat.le_trans (Nat.mul_le_mul_left _ hi) (Nat.div_mul_le_self ..)

theorem factor_pos (k : Nat) : 0 < factor k := Nat.pow_pos (by decide)

theorem amplification_strict (k : Nat) : 2^(k+2) ≤ (4*factor k)^steps := by
  have hk := Nat.mod_add_div k steps
  have he := Nat.mod_lt k steps_pos
  rw [factor,show 4 = 2^2 by decide,← Nat.pow_add,← Nat.pow_mul,Nat.add_mul,
    Nat.mul_comm (span k)]
  apply Nat.pow_le_pow_right (by decide)
  unfold span
  have := steps_pos
  omega

theorem scan_block : 1000043*280873494^4096 < 1000000*280873497^4096 := by decide +kernel

theorem scan_transfer {a b c : Nat} (he : 1000043*a^c < 1000000*b^c) :
    4*a^(c*32768) < b^(c*32768) := by
  have h := Nat.pow_lt_pow_left he (by decide : 32768 ≠ 0)
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at h
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt
    (show 1000000^32768*(4*a^(c*32768)) ≤ 1000043^32768*a^(c*32768) by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)) h)

theorem scan_strict {a b k n : Nat} (h : 1000043*a^4096 < 1000000*b^4096)
    (hab : a ≤ b) (hk : 4096*32768*k ≤ n) :
    4^k * a^n ≤ b^n := by
  have h₁ : 4^k * a^((4096*32768)*k) ≤ b^((4096*32768)*k) := by
    rw [Nat.pow_mul a (4096*32768) _,Nat.pow_mul b (4096*32768) _,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.le_of_lt (scan_transfer h)) _
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left hab _)

theorem baseRate_middle (x : Profile) : baseRate x ≤ middle x :=
  Nat.le_mul_of_pos_left _ (factor_pos _)

theorem middle_le (x : Profile) : middle x ≤ chartRate x :=
  Nat.le_mul_of_pos_left _ (factor_pos _)

theorem baseRate_le (x : Profile) : baseRate x ≤ chartRate x :=
  Nat.le_trans (baseRate_middle _) (middle_le _)

namespace Profile
variable (x : Profile)

theorem cube_cost : 2^x.n ≤ chartRate x := Nat.le_trans x.cube_base (baseRate_le _)

theorem scan_cost : 4^span x.capacity * 280873494^x.n ≤ 280873497^x.n := by
  apply scan_strict scan_block (by decide)
  have he := Nat.mul_div_le x.capacity steps
  have := x.capacity_le
  have := x.k_cap
  unfold span steps at *
  omega

theorem bottom_le : bottom x ≤ top x := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (binom_le x.n x.d))
  rw [← Nat.mul_pow]
  apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 2*100000000 ≤ 280873494) _)
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide)
    x.cushion_pos) x.freq_pos)

theorem base_bound : x.count * baseRate x * 100000000^x.n ≤
    8192*x.cushion*x.freq*280873494^x.n := by
  calc
    _ = baseRate x * bottom x := by unfold bottom; ac_rfl
    _ ≤ top x + top x := by
      rw [baseRate,Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self ..) x.bottom_le
    _ = _ := by rw [← Nat.two_mul,top,show 8192=2*4096 by decide]; ac_rfl

theorem total_bound :
    x.count * chartRate x ≤ (8192*x.cushion*x.freq)*(rate x.n+1) := by
  have h : x.count * chartRate x * 100000000^x.n ≤
      (8192*x.cushion*x.freq)*280873497^x.n := by
    rw [chartRate,middle,← Nat.mul_assoc (factor x.capacity) (factor x.capacity),factor,← Nat.mul_pow]
    calc
      _ = 4^span x.capacity * (x.count * baseRate x * 100000000^x.n) := by
        rw [show 4^span x.capacity = (2*2)^span x.capacity from rfl]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ x.base_bound
      _ = (8192*x.cushion*x.freq)*(4^span x.capacity*280873494^x.n) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ x.scan_cost
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 100000000^x.n from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc _ (rate x.n+1),Nat.mul_comm (rate x.n+1)]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.le_of_lt (cover_lower _ (Nat.pow_pos (by decide)))))

end Profile
end MSSC
