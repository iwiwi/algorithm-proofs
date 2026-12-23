module

public import Convolution.Trade.Cost

@[expose] public section
set_option autoImplicit false

/-! Charge the scans and the extra n bits of each intermediate value.
Allow a constant factor of four for rounding at the endpoint. -/

namespace MSSC.Trade

def weight (i e j n : Nat) :=
  128*(n+2)^2*(n+2) + 64*(n+2)^i + (n+1)*factor e n*(n+2) + 64*(n+2)^j

theorem poly (i e j : Nat) : Poly (fun n => n) (fun n => weight i e j n * 4) := by
  have v := Poly.base (fun n : Nat => n)
  have u := v.add (.const 2)
  have a := (Poly.const 128).mul (u.pow 2)
  have f := a.add ((u.pow e).add (.const 96))
  have z := (a.mul u).add ((Poly.const 64).mul (u.pow i))
  exact ((z.add (((v.add (.const 1)).mul f).mul u)).add
    ((Poly.const 64).mul (u.pow j))).mul (.const 4)

theorem account {n m b t x : Nat} (i e j : Nat)
    (hx : 2^n ≤ x) (ht : t ≤ (n-m+1)*(scale e n (n+b)*x)) :
    scanCost n (n+b) + 32*((n+2)^i*(Wide.scanBudget n b+1)) +
      t + 32*((n+2)^j*(Wide.scanBudget n b+1)) ≤ weight i e j n*((b+1)*x) := by
  have h : n+b+1 ≤ (n+2)*(b+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]; omega
  have hscan : scanCost n (n+b) ≤ 128*(n+2)^2*(n+2)*((b+1)*x) := by
    have h₁ := Nat.mul_le_mul_right ((n+2)^2) (Nat.mul_le_mul_left 128 hx)
    exact Nat.le_trans (Nat.mul_le_mul h₁ h) (Nat.le_of_eq (by ac_rfl))
  have hio (r : Nat) : 32*((n+2)^r*(Wide.scanBudget n b+1)) ≤ 64*(n+2)^r*((b+1)*x) := by
    have h₁ : Wide.scanBudget n b ≤ (b+1)*x := by
      rw [Wide.scanBudget,Nat.mul_comm]; exact Nat.mul_le_mul_left _ hx
    have h₂ : 0 < (b+1)*x :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hx)
    have h₃ : Wide.scanBudget n b+1 ≤ 2*((b+1)*x) := by omega
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₃))
    rw [show 64=32*2 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  have hcore : t ≤ (n+1)*factor e n*(n+2)*((b+1)*x) := by
    apply Nat.le_trans ht
    apply Nat.le_trans (Nat.mul_le_mul (Nat.add_le_add_right (Nat.sub_le n m) 1)
      (Nat.mul_le_mul_right x (Nat.mul_le_mul_left (factor e n) h)))
    exact Nat.le_of_eq (by ac_rfl)
  rw [weight,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hscan (hio i)) hcore) (hio j)

theorem wrap {n b x y k a : Nat} (hw : a*4 ≤ (n+2)^k) (hxy : x ≤ 4*y) :
    a*((b+1)*x) ≤ (n+2)^k*((b+1)*y) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ hw)
  apply Nat.le_trans (Nat.mul_le_mul_left a (Nat.mul_le_mul_left (b+1) hxy))
  exact Nat.le_of_eq (by ac_rfl)

end MSSC.Trade
