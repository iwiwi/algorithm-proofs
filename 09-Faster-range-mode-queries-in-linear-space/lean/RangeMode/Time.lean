module

public import RangeMode.Space

@[expose] public section

/-! Worst-case sequential query time in the Work model. -/
namespace RangeMode.Plan
open Thin Shape

theorem exbits_bound {p : Plan} (h : p.ThinEnough) (big : p.L+1 ≤ p.d) :
    p.shape.exbits ≤ p.L+1 := by
  have hn := Nat.le_trans (Nat.le_mul_of_pos_right _ p.d_pos) (ex_bound h big)
  have hx : 2^p.L < (2:Nat)^(p.L+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold exbits
  by_cases hz : p.shape.exlen = 0
  · simp [hz]
  · exact Nat.succ_le_succ (Nat.le_of_lt_succ
      ((Nat.log2_lt hz).mpr (Nat.lt_of_le_of_lt hn hx)))

theorem time_bound {p : Plan} (h : p.ThinEnough) (big : p.L+1 ≤ p.d) :
    p.shape.time ≤ 320 * (p.L+1)^3 * leaves p.t p.s := by
  let a := p.L+1
  let q := leaves p.t p.s
  have hq : 0 < q := leaves_pos p.t p.s
  have ha : 0 < a := Nat.succ_pos _
  have ha1 := Nat.le_mul_of_pos_right a hq
  have ha2 := Nat.le_mul_of_pos_left q ha
  have hT : 20 + (p.shape.prodTime+8) ≤ 180*a*q := by
    change 20 + (40 + 8*p.L + 110*q + 8) ≤ _
    rw [Nat.mul_assoc]
    unfold a at *
    omega
  have ht : p.L * (20 + (p.shape.prodTime+8) + p.b*(10+(p.shape.prodTime+8)))
      ≤ 180 * a^3 * q := by
    have hn := narrow h
    have hb : p.b+1 ≤ a := by unfold a; omega
    calc
      _ ≤ p.L * ((p.b+1) * (20 + (p.shape.prodTime+8))) := by
        apply Nat.mul_le_mul_left
        rw [Nat.succ_mul]
        have ht := Nat.mul_le_mul_left p.b
          (by omega : 10+(p.shape.prodTime+8) ≤ 20+(p.shape.prodTime+8))
        omega
      _ ≤ a * (a * (180*a*q)) := Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul hb hT)
      _ = _ := by simp only [Nat.pow_succ,Nat.pow_zero]; grind
  have he := exbits_bound h big
  have hh : a ≤ a^3 * q := Nat.le_trans (Nat.le_self_pow (by decide) a) (Nat.le_mul_of_pos_right _ hq)
  unfold time
  change p.shape.exbits*20 + p.L * (20 + (p.shape.prodTime+8) + p.b*(10+(p.shape.prodTime+8))) +
    (p.L-p.b)*18 + 102 ≤ 320 * a^3 * q
  rw [Nat.mul_assoc 320]
  rw [Nat.mul_assoc 180] at ht
  have heq : a = p.L+1 := rfl
  omega

/-- An explicit choice of H for an arbitrary fixed positive target power.
It is deliberately loose to keep the proof wholly integral. -/
theorem parameter_exists (u : Nat) (hu : 0 < u) :
    0 < (2:Nat)^(16*u) ∧
    (120*2^(16*u))^(2*u) ≤ (2:Nat)^(2^(16*u)) := by
  refine ⟨Nat.pow_pos (by decide), ?_⟩
  have hu2 : u ≤ 2^u := Nat.le_of_lt (Nat.lt_pow_self (by decide))
  have hv : (7+16*u)*(2*u) ≤ 2^(16*u) := by
    calc
      _ ≤ (23*u)*(2*u) := Nat.mul_le_mul_right _ (by omega)
      _ = 46*(u*u) := by grind
      _ ≤ 2^6 * (2^u*2^u) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul hu2 hu2)
      _ = 2^(6+(u+u)) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (2^7 * 2^(16*u))^(2*u) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 120 ≤ 2^7)) _
    _ = 2^((7+16*u)*(2*u)) := by rw [← Nat.pow_add, ← Nat.pow_mul 2 _ (2*u)]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hv

theorem time_saving {p : Plan} {u : Nat} (h : p.ThinEnough) (big : p.L+1 ≤ p.d)
    (hu : (120*p.H)^(2*u) ≤ 2^p.H) (hlog : (320*(p.L+1)^3)^(2*u) ≤ p.d) :
    p.shape.time^u ≤ p.d := by
  have hh := Nat.pow_le_pow_left (time_bound h big) (2*u)
  rw [Nat.mul_pow] at hh
  have hs := Nat.le_trans hh (Nat.mul_le_mul hlog (leaves_saving hu))
  rw [Nat.mul_comm 2 u, Nat.pow_mul, ← Nat.pow_two] at hs
  by_cases hsmall : p.shape.time^u ≤ p.d
  · exact hsmall
  · have ht := Nat.pow_lt_pow_left (Nat.lt_of_not_ge hsmall) (by decide : 2 ≠ 0)
    omega

end RangeMode.Plan
