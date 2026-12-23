module

public import Fast.CClimb

@[expose] public section
namespace Fast.Cascade
open Mat

variable {z n y u : ℕ}

theorem descend (hz : 64 ≤ z) (hy : y+z/32=z) : stepCost y ≤ stepCost z := by
  apply Nat.pow_le_pow_right (by decide)
  have he : y ≤ z := by omega
  exact Nat.add_le_add he (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (log_mono he)))
    ((Nat.le_succ _).trans (decrease hz hy)))

theorem reserve (hu : 2 ≤ u) : 4*u+allowance (2*u) ≤ 2^(4*u) := by
  rw [allowance_eq]
  have h1 := Nat.mul_le_mul_left 4 (Nat.lt_two_pow_self (n:=u))
  apply le_trans (b:=2^(u+3))
  · rw [pow_add]; omega
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem widths (hu : 2 ≤ u) (hy : y+u=z) (hn : n ≤ 2^(2*z))
    (hn' : 2^(2*y) < n) (he : 4*u ≤ 2*y) :
    ∃ i t, n = 4*u+allowance (2*u)+(2^(2*u)+allowance (2*u))*(i+i)+t ∧
      t < 2*(2^(2*u)+allowance (2*u)) ∧ i+i ≤ 2^(2*y) := by
  let a := 4*u+allowance (2*u)
  let m := 2^(2*u)+allowance (2*u)
  let i := (n-a)/(2*m)
  let t := (n-a)%(2*m)
  have hp : 0 < m := Nat.add_pos_left (Nat.pow_pos (by decide)) _
  have hr : a ≤ n := (reserve hu).trans ((Nat.pow_le_pow_right (by decide) he).trans hn'.le)
  have h : n = a+m*(i+i)+t := by
    rw [show m*(i+i) = 2*m*i by ring,add_assoc]
    exact (Nat.add_sub_of_le hr).symm.trans (congrArg (a+·) (Nat.div_add_mod _ _).symm)
  refine ⟨i,t,h,Nat.mod_lt _ (by omega),?_⟩
  have h1 : 2^(2*u)*(i+i) ≤ n :=
    (Nat.mul_le_mul_right _ (show 2^(2*u) ≤ m from Nat.le_add_right _ _)).trans (by omega)
  rw [show 2*z=2*u+2*y by omega,pow_add] at hn
  exact Nat.le_of_mul_le_mul_left (h1.trans hn) (Nat.pow_pos (by decide))

variable {F : Type} [Field F] [Fintype F]

theorem induction_rate (hn : n ≤ 2^(2*z)) (hf : Large F n) :
    Rate (walsh F (Fin n)) (stepCost z) := by
  induction z using Nat.strong_induction_on generalizing n with
  | ind z ih =>
    by_cases h : z < 64
    · apply (naive F (Fin n)).more
      rw [Fintype.card_fin]
      exact base_cost h hn
    have hz : 64 ≤ z := by omega
    let u := z/32
    let y := z-u
    have hu : 2 ≤ u := by unfold u; omega
    have hy : y+u=z := by unfold y u; omega
    have hm : y < z := by omega
    have he : 4*u ≤ 2*y := by unfold y u; omega
    by_cases hn' : n ≤ 2^(2*y)
    · exact (ih y hm hn' hf).more (descend hz hy)
    obtain ⟨i,t,e,ht,hi⟩ := widths hu hy hn (lt_of_not_ge hn') he
    have h1 : i ≤ 2^(2*y) := by omega
    have h2 : 2^(2*y) ≤ n := by omega
    have h4 : 2^(4*u) ≤ n := (Nat.pow_le_pow_right (by decide) he).trans h2
    have hr : 2^(2*u)*2^(2*u) ≤ 2^(4*u) := by
      rw [← pow_add,show 2*u+2*u=4*u by omega]
    have hk : 2*2^(2*u) ≤ 2*2^u*(2*2^u) := by
      rw [two_mul u,pow_add, mul_mul_mul_comm 2 (2^u) 2 (2^u)]
      exact Nat.mul_le_mul_right _ (by decide : 2 ≤ 2*2)
    have hd : 16*2^(4*u) ≤ 2^(4*u+4) := by rw [pow_add,mul_comm]; exact le_rfl
    refine (one_step (hf.two (by omega)) (hf.mono h4)
      (hf.mono ((Nat.pow_le_pow_right (by decide) (show 2*u ≤ 4*u by omega)).trans h4))
      (le_refl (2^(2*u))) (Nat.pow_pos (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))
      hr (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hk hd
      (ih y hm h1 (hf.mono (h1.trans h2))) (ih y hm hi (hf.mono (hi.trans h2))) e).more ?_
    exact step_pay hz hy ht

/-- A quantitative nearly square-root Walsh bound with a quadratic polynomial
in the double logarithm in the exponent of the remaining factor. -/
theorem closed (hn : n ≤ 2^(2*z)) (hf : Large F n) :
    Rate (walsh F (Fin n)) (cost z) :=
  (induction_rate hn hf).more (step_le z)

end Fast.Cascade
