module

public import RangeMode.ClipResult

@[expose] public section

namespace RangeMode.Balance
open Probe Packed Thin Digits Deep

def rate (c x : Nat) := 2^(x/c)
def potential (c x : Nat) := rate c x * (c+x%c)
def next (x e y : Nat) := x - 4*e + y

theorem mono (c : Nat) {x y : Nat} (h : x ≤ y) : rate c x ≤ rate c y :=
  Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right h)

theorem quotient {c x y : Nat} (hc : 0 < c) (h : y ≤ x+c) :
    y/c ≤ x/c+1 := by
  apply Nat.le_trans (Nat.div_le_div_right h)
  rw [Nat.add_div_right _ hc]; exact Nat.le_refl _

theorem twice {c x y : Nat} (hc : 0 < c) (h : y ≤ x+c) :
    rate c y ≤ 2*rate c x := by
  rw [rate,rate,← Nat.pow_succ']
  exact Nat.pow_le_pow_right (by decide) (quotient hc h)

theorem increment {c : Nat} (hc : 0 < c) (x : Nat) :
    potential c (x+1) = potential c x + rate c x := by
  have ha := Nat.div_add_mod' x c
  have hb := Nat.div_add_mod' (x+1) c
  have hl : x/c ≤ (x+1)/c := Nat.div_le_div_right (c := c) (Nat.le_succ x : x ≤ x+1)
  have hh := quotient (x := x) (y := x+1) hc (by omega)
  rcases Nat.eq_or_lt_of_le hl with he | he
  · rw [← he] at hb
    rw [potential,potential,rate,← he,show (x+1)%c=x%c+1 by omega,
      ← Nat.add_assoc,Nat.mul_succ]
    rfl
  have h₁ := Nat.mod_lt x hc
  have h₂ := Nat.mod_lt (x+1) hc
  have heq : (x+1)/c=x/c+1 := by omega
  rw [heq,Nat.succ_mul] at hb
  rw [potential,potential,rate,heq,Nat.pow_succ,show (x+1)%c=0 by omega,
    Nat.add_zero,Nat.mul_assoc,Nat.two_mul,show c+c=c+x%c+1 by omega,Nat.mul_succ]; rfl

theorem rise {c : Nat} (hc : 0 < c) (x y : Nat) :
    potential c x + rate c x*y ≤ potential c (x+y) ∧
    potential c (x+y) ≤ potential c x + rate c (x+y)*y := by
  induction y with
  | zero => simp
  | succ y ih =>
    have hh := mono c (Nat.le_add_right x y)
    have he : rate c (x+y) ≤ rate c (x+y+1) := mono c (Nat.le_succ (x+y) : x+y ≤ x+y+1)
    have ht := Nat.mul_le_mul_right y he
    rw [← Nat.add_assoc,increment hc,Nat.mul_succ,Nat.mul_succ]
    omega

theorem step {c e y : Nat} (hc : 0 < c) (he : 4*e ≤ c) (hy : y ≤ c) (x : Nat) :
    potential c (next x e y) + 2*(rate c x*e) ≤
      potential c x + 2*(rate c x*y)+3*c := by
  have hh := (rise hc (x-4*e) y).2
  have ht := Nat.mul_le_mul_right y (twice (x := x) (y := x-4*e+y) hc (by omega))
  rw [Nat.mul_assoc] at ht
  unfold next
  by_cases hx : 4*e ≤ x
  · have hu := (rise hc (x-4*e) (4*e)).1
    rw [Nat.sub_add_cancel hx,Nat.mul_left_comm _ 4] at hu
    have hv := Nat.mul_le_mul_right e (twice (x := x-4*e) (y := x) hc (by omega))
    rw [Nat.mul_assoc] at hv
    omega
  · have hr : rate c x = 1 := by rw [rate,Nat.div_eq_of_lt (by omega),Nat.pow_zero]
    have h₀ : potential c (x-4*e)=c := by simp [potential,rate,Nat.sub_eq_zero_of_le (by omega : x ≤ 4*e)]
    rw [hr,Nat.one_mul] at ht
    rw [hr,Nat.one_mul,Nat.one_mul]
    omega

end RangeMode.Balance
