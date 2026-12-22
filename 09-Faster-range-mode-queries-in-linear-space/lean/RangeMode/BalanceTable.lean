module

public import RangeMode.BalanceResult

@[expose] public section

namespace RangeMode.Balance
open Probe Packed Thin Digits Deep

/-- Use simple integer upper bounds obtained by averaging the
enumerable costs. -/
structure Table where
  requests : Nat
  choices : Nat
  rounds : Nat
  cap : Nat
  options : 0 < choices
  value : Nat → Nat → Nat → Nat

namespace Table

def game (p : Table) : Game where
  r := p.requests
  s := p.choices
  t := p.rounds
  c := 4*(p.cap+1)
  hc := by omega
  hs := p.options
  cost := p.value
  mean := fun i j => total p.choices (p.value i j)/p.choices+1

def Fits (p : Table) := ∀ i < p.requests, ∀ j < p.rounds, ∀ a < p.choices, p.value i j a ≤ p.cap

theorem fair {p : Table} (h : p.Fits) : p.game.Fair := by
  constructor
  · intro i hi j hj a ha
    have := h i hi j hj a ha
    change p.value i j a ≤ 4*(p.cap+1); omega
  · intro i hi j hj
    have hh := total_bound (n := p.choices) (h i hi j hj)
    have hb := Nat.div_le_div_right (c := p.choices) hh
    rw [Nat.mul_comm p.choices,Nat.mul_div_cancel _ p.options] at hb
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ hb)
  · intro i _ j _
    change total p.choices (p.value i j) ≤ p.choices*(_+1)
    have hh := Nat.mod_add_div (total p.choices (p.value i j)) p.choices
    have hv := Nat.mod_lt (total p.choices (p.value i j)) p.options
    rw [Nat.mul_add,Nat.mul_one]; omega

theorem mean_bound {p : Table} {i T : Nat}
    (h : total p.choices (fun a => total p.rounds (fun j => p.value i j a)) ≤ p.choices*T) :
    total p.rounds (p.game.mean i) ≤ T+p.rounds := by
  change total p.rounds (fun j => total p.choices (p.value i j)/p.choices+1) ≤ _
  rw [total_add,total_const,Nat.mul_one]
  apply Nat.add_le_add_right
  apply Nat.le_of_mul_le_mul_left _ p.options
  rw [← total_scale]
  rw [total_flip p.choices p.rounds] at h
  apply Nat.le_trans _ h
  apply total_le; intro j _
  rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..

theorem simultaneous {p : Table} {L : Nat} (h : p.Fits)
    (hl : p.requests*(1+3*p.rounds) < 2^L) {i T : Nat} (hi : i < p.requests)
    (ht : total p.choices (fun a => total p.rounds (fun j => p.value i j a)) ≤ p.choices*T) :
    total p.rounds (fun j => p.value i j (p.game.seed j)) <
      L*(4*(p.cap+1))+4*(T+p.rounds) :=
  Nat.lt_of_lt_of_le (Game.simultaneous (fair h) hl i hi)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (mean_bound ht)) _)

end Table

end RangeMode.Balance
