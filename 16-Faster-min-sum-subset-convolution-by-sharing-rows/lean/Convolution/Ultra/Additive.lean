module

public import Convolution.Ultra.Meter

@[expose] public section
set_option autoImplicit false

/-! An additive exponential term covers every width, including
width zero. Neither exponent is used by the program. -/

namespace MSSC.Ultra
open Wide

theorem power_cost (e n l : Nat) :
    power e n ^ (l+1) = 2^(((2*e+3)*(l+1))*n) := by
  unfold power
  rw [← Nat.pow_mul,Nat.mul_right_comm]

theorem pad_budget {n b t : Nat} (ht : 0 < t) (hb : b+1 ≤ t) (l : Nat) :
    t^l * (scanBudget n b + 1) ≤ 2 * (scanBudget n (b+t^(l+1))+1) := by
  have h : scanBudget n b+1 ≤ 2 * (2^n*t) := by
    have hp := Nat.mul_pos (show 0 < 2^n from Nat.pow_pos (by decide)) ht
    have := Nat.mul_le_mul_left (2^n) hb
    unfold scanBudget; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_left_comm (t^l),Nat.mul_left_comm (t^l),← Nat.pow_succ]
  apply Nat.mul_le_mul_left
  apply Nat.le_succ_of_le
  exact Nat.mul_le_mul_left _ (Nat.le_succ_of_le (Nat.le_add_left ..))

theorem small_budget (e l n b : Nat) (h : b+1 ≤ power e n) :
    (n+extra e * power e n+2)^l * (scanBudget n b+1) ≤
      ((n+extra e+2)^l*2)*(scanBudget n (b+2^(((2*e+3)*(l+1))*n))+1) := by
  let t := power e n
  have u : n+extra e*t+2 ≤ (n+extra e+2)*t := by
    rw [Nat.add_mul,Nat.add_mul]
    have := Nat.le_mul_of_pos_right n (show 0 < t from power_pos ..)
    have := Nat.le_mul_of_pos_right 2 (show 0 < t from power_pos ..)
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left u l))
  rw [Nat.mul_pow,Nat.mul_assoc,Nat.mul_assoc,← power_cost]
  exact Nat.mul_le_mul_left _ (pad_budget (power_pos e n) h l)

theorem budget_mono {n b v : Nat} (h : b ≤ v) : scanBudget n b + 1 ≤ scanBudget n v + 1 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)) _

theorem singly :
    ∃ c k, ∀ p : Input,
      Performs program.program p.raw (encode p.n p.solve)
        ((p.n+2)^k*(scanBudget p.n (p.b+2^(c*p.n))+1)) := by
  obtain ⟨e,he⟩ := Instance.bounded
  obtain ⟨l,hl⟩ := program.realized
  obtain ⟨k,hk⟩ := (((((Poly.base (fun n : Nat => n)).add (.const (extra e))).add
    (.const 2)).pow l).mul (.const 2))
  refine ⟨(2*e+3)*(l+1),k,fun p => ?_⟩
  have u : (p.n + extra e + 2)^l * 2 ≤ (p.n+2)^k := hk p.n
  by_cases h : power e p.n ≤ p.b+1
  · let z : Ticket := ⟨p,p.n+extra e,Nat.le_add_right ..,e,he,fits_large e p.n p.b h⟩
    exact (hl z).weaken (Nat.mul_le_mul
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)) u)
      (budget_mono (Nat.le_add_right ..)))
  · let z : Ticket := ⟨p,p.n+extra e * power e p.n,Nat.le_add_right ..,e,he,fits_small ..⟩
    exact (hl z).weaken (Nat.le_trans (small_budget e l p.n p.b (Nat.le_of_not_ge h))
      (Nat.mul_le_mul_right _ u))

end MSSC.Ultra
