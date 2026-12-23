module

public import Fast.CLayout

@[expose] public section
namespace Fast.Cascade
open Mat

variable {z y a u c m r t g p q L U d : ℕ}

theorem log_mono (e : y ≤ z) : y.log2 ≤ z.log2 := by
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.log_mono_right e

theorem bill (hl : 0 < L) (hu : 0 < U) (hc : 0 < c)
    (hm : m ≤ c) (hr : r ≤ 4*U) (ht : t ≤ 2*(m+U))
    (hg : g ≤ 16*U*L) (hp : p ≤ L) (hq : q ≤ 3*L*c) :
    coreRate m (guessRate p g (U*(c+1)) q) c +
      ((r+U+t)*3+(U*(c+1)+1))+1 ≤ 2048*L^3*U*c := by
  rw [mul_assoc] at hg hq
  have h1 : c ≤ L*c := Nat.le_mul_of_pos_left _ hl
  have h2 : 1 ≤ U*L := Nat.mul_pos hu hl
  have h3 := Nat.mul_le_mul
    (show 2*g+1 ≤ 33*(U*L) by omega) (show q+2 ≤ 5*(L*c) by omega)
  have h4 : U*c ≤ U*L*(L*c) := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hl) h1
  have h5 : U ≤ U*c := Nat.le_mul_of_pos_right _ hc
  have h6 : c ≤ U*c := Nat.le_mul_of_pos_left _ hu
  have h7 : U*(c+1)+(2*g+1)*(q+2)+1 ≤ 170*(U*L*(L*c)) := by
    rw [Nat.mul_succ]
    rw [mul_mul_mul_comm 33,show 33*5=165 by decide] at h3
    omega
  have h8 := Nat.mul_le_mul hp h7
  rw [show L*(170*(U*L*(L*c)))=170*(L^3*U*c) by ring] at h8
  have h9 : U*c ≤ L^3*U*c := Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos hl))
  rw [Nat.mul_succ U] at h8
  unfold coreRate guessRate
  rw [Nat.mul_succ U,show 2048*L^3*U*c=2048*(L^3*U*c) by ring]
  omega

def price (u t c : ℕ) := layoutPrice (2*u) (4*u) (2^(2*u)) (2*2^u) (4*u+4) t c

theorem allowance_eq (u : ℕ) : allowance (2*u) = 2^u := by simp [allowance]

theorem price_bound (hu : 2 ≤ u) (h : 2*u ≤ z) (hc : 2^(8*(2*u)) ≤ c)
    (ht : t < 2*(2^(2*u)+allowance (2*u))) :
    price u t c ≤ 2^(2048*(z.log2+1)) * 2^u * c := by
  let L : ℕ := 2^(512*(z.log2+1))
  have hl : 0 < L := Nat.pow_pos (by decide)
  have hu' : 0 < (2:ℕ)^u := Nat.pow_pos (by decide)
  have hc' : 0 < c := lt_of_lt_of_le (Nat.pow_pos (by decide)) hc
  have hm : 2^(2*u) ≤ c := (Nat.pow_le_pow_right (by decide) (by omega)).trans hc
  have hh : 2^(z.log2+1) ≤ L := by
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  have hp : copies (2*u) ≤ L :=
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (log_mono h))).trans hh
  have hz : z ≤ L := Nat.lt_log2_self.le.trans hh
  have hg : 2*2^u*(4*u+4) ≤ 16*2^u*L := by
    rw [mul_right_comm 2,mul_right_comm 16]
    exact Nat.mul_le_mul_right _ (by omega)
  have hq : waves (2*u) (c+1) ≤ 3*L*c := by
    have e : 512*((2*u).log2+1) ≤ 512*(z.log2+1) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_succ (log_mono h))
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) e)
      (show c+1+2^(8*(2*u)) ≤ 3*c by omega)).trans (le_of_eq (by rw [← mul_assoc,mul_comm _ 3]))
  unfold price layoutPrice
  rw [allowance_eq] at ht ⊢
  have hr : 4*u ≤ 4*2^u := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  apply (bill hl hu' hc' hm hr ht.le hg hp hq).trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  rw [show 2048=(2:ℕ)^11 by decide]
  unfold L
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [show (2:ℕ)^11 = 2048 by decide]
  omega

end Fast.Cascade
