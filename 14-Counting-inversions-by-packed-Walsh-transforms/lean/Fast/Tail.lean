module

public import Fast.Spectrum

@[expose] public section
namespace Fast

/-- Number of ones in a binary address. -/
def ones {J : Type} [Fintype J] (x : Bits J) :=
  (Finset.univ.filter fun i => x i = 1).card

def Near (m g a : ℕ) := 2*a < m+g ∧ m < 2*a+g

variable {J : Type} [Fintype J] {a b k d : ℕ}

theorem ones_le (x : Bits J) : ones x ≤ Fintype.card J :=
  Finset.card_le_univ _

theorem sum_bit (x : Bits J) : (∑ j, x j) = (ones x : Bit) := by
  have h (j : J) : x j = if x j = 1 then 1 else 0 := by
    rcases bit_alt (x j) with e|e <;> simp [e]
  rw [Fintype.sum_congr _ _ h,Finset.sum_boole]
  rfl

theorem sum_signs {F : Type} [Field F] (x : Bits J) :
    (∑ j, chi F (x j)) = (Fintype.card J:F) - 2*(ones x:F) := by
  have h (j : J) : chi F (x j) = 1 - 2*(if x j = 1 then (1:F) else 0) := by
    rcases bit_alt (x j) with e|e <;> simp [e]; ring
  rw [Fintype.sum_congr _ _ h,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rfl

theorem bernoulli (m n : ℕ) (h : n ≤ m) :
    m^n * (m-n) ≤ (m-1)^n*m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    calc
      _ = m^n * (m * (m-(n+1))) := by ring
      _ ≤ m^n * ((m-n) * (m-1)) := by
        apply Nat.mul_le_mul_left
        obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
        rw [show n.succ+u-n = 1+u by omega,show n.succ+u-1 = n+u by omega,
          show n.succ+u-(n+1) = u by omega]
        nlinarith
      _ = (m^n * (m-n))*(m-1) := by ring
      _ ≤ ((m-1)^n*m)*(m-1) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = _ := by ring

theorem loss_half (m n : ℕ) (hm : 0 < m) (hn : 2*n ≤ m) :
    m^n ≤ 2*(m-1)^n := by
  apply Nat.le_of_mul_le_mul_right _ hm
  have e := bernoulli m n (by omega)
  calc
    _ ≤ m^n * (2*(m-n)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(m^n*(m-n)) := by ring
    _ ≤ 2*((m-1)^n*m) := Nat.mul_le_mul_left _ e
    _ = _ := by ring

theorem boost (hk : 0 < k) (ha : k*d ≤ a) : 2^d * k^a ≤ (k+1)^a := by
  have h : 2*k^k ≤ (k+1)^k := by
    cases k with
    | zero => omega
    | succ n =>
      have h' := first_terms (n+1) 1 n
      rw [show 2*(n+1)^(n+1) = (n+1)^(n+1)+(n+1)*1*(n+1)^n by ring]
      exact h'
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [pow_add,pow_add,pow_mul,pow_mul,← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left (by omega) _)

theorem large_weight (hk : 0 < k) (hs : 2*b ≤ k*k) (ha : b+k*d ≤ a) :
    2^d*k^(a+b) ≤ 2*((k+1)^a*(k-1)^b) := by
  obtain ⟨c,e⟩ := Nat.exists_eq_add_of_le (show b ≤ a by omega)
  have h := boost hk (show k*d ≤ c by omega)
  have t := loss_half _ _ (Nat.mul_pos hk hk) hs
  have u : k*k-1 = (k+1)*(k-1) := by
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le hk
    rw [e,show 1+n-1=n by omega,Nat.sub_eq_of_eq_add (show (1+n)*(1+n)=(1+n+1)*n+1 by ring)]
  rw [u,mul_pow,mul_pow] at t
  rw [e,pow_add,pow_add,pow_add]
  calc
    _ = (2^d*k^c)*(k^b*k^b) := by ring
    _ ≤ _ := Nat.mul_le_mul h t
    _ = _ := by ring

variable [DecidableEq J]

def weight (u v : ℕ) (x : Bits J) := u^(ones x)*v^(Fintype.card J-ones x)

omit [DecidableEq J] in
theorem weight_prod (u v : ℕ) (x : Bits J) :
    weight u v x = ∏ j, if x j = 1 then u else v := by
  have e := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => x i = 1)
  rw [Finset.card_univ] at e
  rw [weight,ones,Finset.prod_ite,Finset.prod_const,Finset.prod_const,
    Nat.sub_eq_of_eq_add (Nat.add_comm _ _ |>.trans e).symm]

theorem weight_sum (u v : ℕ) (x : Bits J) :
    ∑ y : Bits J, weight u v (x+y) = (u+v)^Fintype.card J := by
  rw [show (∑ y : Bits J, weight u v (x+y)) = ∑ y : Bits J, weight u v y from
    Equiv.sum_comp (Equiv.addLeft x) (weight u v)]
  have e : (∑ t : Bit, if t = 1 then u else v) = u+v := by
    have eu : (Finset.univ : Finset Bit) = {0,1} := by decide
    simp [eu,Nat.add_comm]
  simp only [weight_prod]
  rw [← Fintype.prod_sum (fun (_ : J) (t : Bit) => if t = 1 then u else v),e]
  simp

/-- An integer-only tail bound, including both tails. -/
theorem far_count (x : Bits J) (hk : 0 < k) (hs : 2*Fintype.card J ≤ k*k)
    (d : ℕ) [DecidablePred (fun y => ¬Near (Fintype.card J) (k*d) (ones (x+y)))] :
    Fintype.card {y // ¬Near (Fintype.card J) (k*d) (ones (x+y))} * 2^d ≤
      4*2^(Fintype.card J) := by
  let m := Fintype.card J
  let bad := fun y => ¬Near m (k*d) (ones (x+y))
  let s := Finset.univ.filter bad
  let w := fun y => 2*(weight (k+1) (k-1) (x+y)+weight (k-1) (k+1) (x+y))
  have h (y : Bits J) (hy : y ∈ s) : 2^d*k^m ≤ w y := by
    have hn := (Finset.mem_filter.mp hy).2
    unfold bad Near at hn
    let a := ones (x+y)
    have ha : a ≤ m := ones_le _
    have e : a+(m-a) = m := by omega
    change ¬(2*a < m+k*d ∧ m < 2*a+k*d) at hn
    change 2^d*k^m ≤ 2*((k+1)^a*(k-1)^(m-a)+(k-1)^a*(k+1)^(m-a))
    by_cases he : m+k*d ≤ 2*a
    · have t := large_weight hk (show 2*(m-a) ≤ k*k by unfold m at *; omega)
        (show m-a+k*d ≤ a by omega)
      rw [e] at t
      exact t.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    have t := large_weight hk (show 2*a ≤ k*k by unfold m at *; omega)
      (show a+k*d ≤ m-a by omega)
    rw [Nat.add_comm (m-a) a,e,Nat.mul_comm ((k+1)^(m-a))] at t
    exact t.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  rw [Fintype.card_subtype]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=m) hk)
  change s.card * 2^d * k^m ≤ 4 * 2^m * k^m
  calc
    _ = ∑ _ ∈ s, 2^d*k^m := by simp [Nat.mul_assoc]
    _ ≤ ∑ y ∈ s, w y := Finset.sum_le_sum h
    _ ≤ ∑ y, w y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      unfold w
      rw [← Finset.mul_sum,Finset.sum_add_distrib,weight_sum,weight_sum,
        show k+1+(k-1) = 2*k by omega,show k-1+(k+1) = 2*k by omega,mul_pow]
      unfold m
      ring

end Fast
