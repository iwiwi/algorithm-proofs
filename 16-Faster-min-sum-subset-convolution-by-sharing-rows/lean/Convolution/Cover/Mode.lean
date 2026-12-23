module

public import Convolution.Cover.Binomial

@[expose] public section
set_option autoImplicit false

/-! A mode of the integer-weighted binomial expansion captures a
polynomial fraction of its entire mass, including when b is zero. -/

namespace MSSC

def mode (n a b : Nat) := b*(n+1)/(a+b)
variable {n a b j k : Nat}

theorem mode_le (ha : 0 < a) (n b : Nat) : mode n a b ≤ n := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < a+b)).mpr
  rw [Nat.mul_add (n.succ) a b,Nat.mul_comm b]
  have := Nat.mul_pos (Nat.succ_pos n) ha
  exact Nat.lt_add_of_pos_left this

theorem mode_lower (_ha : 0 < a) (n b : Nat) : (a+b)*mode n a b ≤ b*(n+1) :=
  Nat.mul_div_le ..

theorem mode_upper (ha : 0 < a) (n b : Nat) : b*(n+1) < (a+b)*(mode n a b+1) := by
  have h := Nat.mod_lt (b*(n+1)) (show 0 < a+b by omega)
  have he := Nat.div_add_mod (b*(n+1)) (a+b)
  rw [Nat.mul_add (a+b),Nat.mul_one,mode]; omega

theorem weight_ratio (h : k < n) (a b : Nat) :
    (k+1)*a * termWeight n a b (k+1) = (n-k)*b * termWeight n a b k := by
  rw [termWeight,termWeight,Nat.pow_succ b]
  have e : a^(n-k) = a^(n-(k+1))*a := by
    rw [← Nat.pow_succ]; congr 1; omega
  rw [e]
  calc
    _ = (binom n (k+1)*(k+1))*(a*a^(n-(k+1))*b^k*b) := by ac_rfl
    _ = _ := by rw [binom_ratio h]; ac_rfl

theorem weight_up (ha : 0 < a) (h : k < mode n a b) :
    termWeight n a b k ≤ termWeight n a b (k+1) := by
  have hk := Nat.lt_of_lt_of_le h (mode_le ha ..)
  have hg : (k+1)*a ≤ (n-k)*b := by
    have he := Nat.le_trans (Nat.mul_le_mul_left (a+b) h) (mode_lower ha ..)
    change (a+b)*(k+1) ≤ b*(n+1) at he
    rw [Nat.add_mul,Nat.mul_comm a,Nat.mul_succ b,Nat.mul_succ b] at he
    rw [Nat.mul_comm _ b,Nat.mul_sub]; omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos k) ha)
  rw [weight_ratio hk]
  exact Nat.mul_le_mul_right _ hg

theorem weight_down (ha : 0 < a) (h : mode n a b ≤ k) (hk : k < n) :
    termWeight n a b (k+1) ≤ termWeight n a b k := by
  have hg : (n-k)*b ≤ (k+1)*a := by
    have he := Nat.lt_of_lt_of_le (mode_upper ha n b)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1))
    rw [Nat.add_mul,Nat.mul_comm a,Nat.mul_succ b,Nat.mul_succ b] at he
    rw [Nat.mul_comm _ b,Nat.mul_sub]; omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos k) ha)
  rw [weight_ratio hk]
  exact Nat.mul_le_mul_right _ hg

theorem peak (ha : 0 < a) (hk : k ≤ n) :
    termWeight n a b k ≤ termWeight n a b (mode n a b) := by
  rcases Nat.le_total k (mode n a b) with h|h
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
    suffices ∀ j, j ≤ r → termWeight n a b k ≤ termWeight n a b (k+j) by
      simpa only [← hr] using this r (Nat.le_refl _)
    intro j
    induction j with
    | zero => exact fun _ => Nat.le_refl _
    | succ j ih => exact fun hj => Nat.le_trans (ih (by omega)) (weight_up ha (by omega))
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction r with
    | zero => exact Nat.le_refl _
    | succ r ih =>
      exact Nat.le_trans (weight_down ha (Nat.le_add_right _ _) hk) (ih (by omega))

theorem mode_mass (ha : 0 < a) (n b : Nat) :
    (a+b)^n ≤ (n+1) * (binom n (mode n a b) * (a^(n-mode n a b) * b^mode n a b)) := by
  rw [← termWeight_sum]
  have h := mass_bound (xs := List.range (n+1)) (f := termWeight n a b)
    (fun _ hk => peak ha (Nat.le_of_lt_succ (List.mem_range.mp hk)))
  rw [List.length_range] at h
  exact h

end MSSC
