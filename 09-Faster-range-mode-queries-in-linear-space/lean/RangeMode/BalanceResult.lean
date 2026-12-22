module

public import RangeMode.BalanceChoose
public import RangeMode.RunWidth

@[expose] public section

namespace RangeMode.Balance
open Probe Packed Thin Digits Deep

namespace Game

theorem seed_lt (p : Game) (j : Nat) : p.seed j < p.s := p.best_lt _ _

theorem paid (p : Game) (i k : Nat) :
    total k (fun j => p.cost i j (p.seed j)) ≤ p.state k i+4*total k (p.mean i) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [total,show total (k+1) (p.mean i) = total k (p.mean i)+p.mean i k from rfl,state]
    change total k (fun j => p.cost i j (p.seed j)) + p.cost i k (p.seed k) ≤
      next (p.state k i) (p.mean i k) (p.cost i k (p.seed k))+_
    unfold next; omega

theorem rate_le {p : Game} (h : p.Fair) {i k : Nat} (hi : i < p.r) (hk : k ≤ p.t) :
    rate p.c (p.state k i) ≤ p.r*(1+3*k) := by
  apply Nat.le_of_mul_le_mul_right _ p.hc
  have hh : potential p.c (p.state k i) ≤ p.sum (p.state k) :=
    Run.Roots.one_le hi (fun j => potential p.c (p.state k j))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) (Nat.le_trans hh (bound h hk))

theorem excess {p : Game} (h : p.Fair) {L i k : Nat} (hi : i < p.r) (hk : k ≤ p.t)
    (hL : p.r*(1+3*p.t) < 2^L) : p.state k i < L*p.c := by
  have ht := Nat.mul_le_mul_left p.r (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hk) 1)
  have he := Nat.lt_of_le_of_lt (Nat.le_trans (rate_le h hi hk) ht) hL
  exact (Nat.div_lt_iff_lt_mul p.hc).mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he)

/-- A deterministic common choice per round, valid for every request.
Only the number of rounds, number of requests and individual cap
appear in the extra charge. -/
theorem simultaneous {p : Game} (h : p.Fair) {L : Nat}
    (hL : p.r*(1+3*p.t) < 2^L) (i : Nat) (hi : i < p.r) :
    total p.t (fun j => p.cost i j (p.seed j)) < L*p.c+4*total p.t (p.mean i) :=
  Nat.lt_of_le_of_lt (p.paid i p.t) (Nat.add_lt_add_right (excess h hi (Nat.le_refl _) hL) _)

theorem weight_bound {p : Game} (h : p.Fair) {j a : Nat} (hj : j < p.t) (ha : a < p.s) :
    p.weighted (p.state j) j a ≤ p.r*(1+3*j)*p.c := by
  apply Nat.le_trans _ (bound h (Nat.le_of_lt hj))
  apply total_le
  intro i hi
  exact Nat.mul_le_mul_left _ (Nat.le_trans (h.size i hi j hj _ ha) (Nat.le_add_right ..))

end Game

end RangeMode.Balance
