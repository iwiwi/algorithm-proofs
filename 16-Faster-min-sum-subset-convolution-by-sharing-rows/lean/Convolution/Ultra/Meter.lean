module

public import Convolution.Ultra.Signed

@[expose] public section
set_option autoImplicit false

/-! All cases use one program. A larger analysis parameter pays
for selection at small widths. For wide inputs a fixed additive
constant in the parameter suffices. -/

namespace MSSC.Ultra
open Wide

def extra (e : Nat) := 2^(2*e+1)
def power (e n : Nat) := 2^((2*e+3)*n)

theorem extra_pos (e : Nat) : 0 < extra e := Nat.pow_pos (by decide)
theorem power_pos (e n : Nat) : 0 < power e n := Nat.pow_pos (by decide)

theorem short_bound (e n : Nat) :
    (Pivot.amount n+2)^e*(1+1)*2^height n ≤ extra e * power e n := by
  have h : Pivot.amount n+2 ≤ 2^(2*n+2) := by
    rw [Nat.pow_add,Nat.pow_mul,show 2^2=4 from rfl,Pivot.amount]
    have : 0 < 4^n := Nat.pow_pos (by decide)
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right (1+1) (Nat.pow_le_pow_left h e)))
  unfold height extra power
  rw [← Nat.pow_mul,← Nat.pow_succ,← Nat.pow_add,← Nat.pow_add]
  apply Nat.le_of_eq
  congr 1
  rw [Nat.add_mul,Nat.mul_right_comm 2 n e,Nat.add_mul]
  omega

theorem fits_large (e n b : Nat) (h : power e n ≤ b+1) :
    (Pivot.amount n+2)^e*(1+1) ≤ (n+extra e+2)*(chunk n (b+1)+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^height n)
  apply Nat.le_trans (short_bound ..)
  rw [Nat.mul_assoc _ (chunk n (b+1)+1)]
  apply Nat.mul_le_mul (by omega)
  apply Nat.le_trans (Nat.le_trans h (cover ..))
  unfold length
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem fits_small (e n b : Nat) :
    (Pivot.amount n+2)^e*(1+1) ≤ (n+extra e*power e n+2)*(chunk n (b+1)+1) := by
  have h := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))) (short_bound e n)
  exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem tall :
    ∃ k, ∀ p : Input, threshold p.n ≤ p.b+1 →
      Performs program.program p.raw (encode p.n p.solve)
        ((p.n+2)^k*(scanBudget p.n p.b+1)) := by
  obtain ⟨e,he⟩ := Instance.bounded
  obtain ⟨l,hl⟩ := program.realized
  let s := 2^(4*e*e+2*e+1)
  obtain ⟨k,hk⟩ := ((((Poly.base (fun n : Nat => n)).add (.const s)).add (.const 2)).pow l)
  refine ⟨k,fun p h => ?_⟩
  have hw : (Pivot.amount p.n+2)^e*(1+1) ≤ (p.n+s+2)*(chunk p.n (p.b+1)+1) :=
    Nat.le_trans (Pivot.inflate ..) (Nat.mul_le_mul (show s ≤ p.n+s+2 by omega)
      (Nat.le_succ_of_le (width_bound h)))
  let z : Ticket := ⟨p,p.n+s,Nat.le_add_right ..,e,he,hw⟩
  exact (hl z).weaken (Nat.mul_le_mul_right _ (hk p.n))

end MSSC.Ultra
