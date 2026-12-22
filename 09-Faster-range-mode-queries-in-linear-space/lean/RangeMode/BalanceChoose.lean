module

public import RangeMode.BalancePotential

@[expose] public section

namespace RangeMode.Balance
open Probe Packed Thin Digits Deep

/-- t rounds, r requests and s choices per round. cost i j a
charges request i for choosing a in round j. -/
structure Game where
  r : Nat
  s : Nat
  t : Nat
  c : Nat
  hc : 0 < c
  hs : 0 < s
  cost : Nat → Nat → Nat → Nat
  mean : Nat → Nat → Nat

namespace Game

structure Fair (p : Game) : Prop where
  size : ∀ i < p.r, ∀ j < p.t, ∀ a < p.s, p.cost i j a ≤ p.c
  cap : ∀ i < p.r, ∀ j < p.t, 4*p.mean i j ≤ p.c
  avg : ∀ i < p.r, ∀ j < p.t, total p.s (p.cost i j) ≤ p.s*p.mean i j

def weighted (p : Game) (x : Vec) (j a : Nat) :=
  total p.r fun i => rate p.c (x i)*p.cost i j a
def target (p : Game) (x : Vec) (j : Nat) :=
  total p.r fun i => rate p.c (x i)*p.mean i j
def best (p : Game) (x : Vec) (j : Nat) := Meet.least p.s (p.weighted x j)
def play (p : Game) (x : Vec) (j i : Nat) :=
  next (x i) (p.mean i j) (p.cost i j (p.best x j))
def state (p : Game) : Nat → Vec
  | 0 => fun _ => 0
  | j+1 => p.play (p.state j) j
def seed (p : Game) (j : Nat) := p.best (p.state j) j
def sum (p : Game) (x : Vec) := total p.r fun i => potential p.c (x i)

theorem best_lt (p : Game) (x : Vec) (j : Nat) : p.best x j < p.s :=
  (Meet.least_spec p.hs _).1

theorem below {p : Game} (h : p.Fair) (x : Vec) {j : Nat} (hj : j < p.t) :
    p.weighted x j (p.best x j) ≤ p.target x j := by
  apply Nat.le_of_mul_le_mul_left _ p.hs
  apply Nat.le_trans (Meet.least_spec p.hs (p.weighted x j)).2
  unfold weighted target
  rw [total_flip,← total_scale]
  apply total_le
  intro i hi
  rw [total_scale,Nat.mul_left_comm p.s]
  exact Nat.mul_le_mul_left _ (h.avg i hi j hj)

theorem growth {p : Game} (h : p.Fair) (x : Vec) {j : Nat} (hj : j < p.t) :
    p.sum (p.play x j) ≤ p.sum x + p.r*(3*p.c) := by
  have hh := total_le (n := p.r) fun i hi => step p.hc (h.cap i hi j hj)
    (h.size i hi j hj _ (p.best_lt x j)) (x i)
  rw [total_add,total_add,total_add,total_const,total_scale,total_scale] at hh
  change p.sum (p.play x j) + 2*p.target x j ≤ p.sum x +
    2*p.weighted x j (p.best x j) + p.r*(3*p.c) at hh
  have := below h x hj; omega

theorem bound {p : Game} (h : p.Fair) {j : Nat} (hj : j ≤ p.t) :
    p.sum (p.state j) ≤ p.r*(1+3*j)*p.c := by
  induction j with
  | zero => simp [sum,state,potential,rate,total_const]
  | succ j ih =>
    have he := growth h (p.state j) hj
    rw [state,show 1+3*(j+1)=1+3*j+3 by omega,Nat.mul_add,Nat.add_mul,Nat.mul_assoc p.r 3]
    exact Nat.le_trans he (Nat.add_le_add_right (ih (by omega)) _)

end Game

end RangeMode.Balance
