module
public import Reach.Target

@[expose] public section

/-! Size scale and amortized work in natural numbers. One unit of
physical work means an elementary insertion, deletion or rotation patch.
A polylogarithmic factor covers the tree and per-word costs. -/
namespace Reach.Cost
open Model

def radius (n : Nat) := 2 ^ ((logScale n + 1) / 2)

theorem square (n : Nat) :
    n+2 ≤ radius n ^ 2 ∧ radius n ^ 2 ≤ 4*(n+2) := by
  unfold radius logScale
  rw [← Nat.pow_mul]
  have low : (n+2).log2+1 ≤ (((n+2).log2+1+1)/2)*2 := by omega
  have high : (((n+2).log2+1+1)/2)*2 ≤ (n+2).log2+2 := by omega
  constructor
  · exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide) low)
  · have le := Nat.pow_le_pow_right (n := 2) (by decide) high
    rw [Nat.pow_add] at le
    have base := Nat.log2_self_le (n := n+2) (by omega)
    omega

theorem radius_pos (n : Nat) : 0 < radius n := Nat.pow_pos (by decide)

def factor (n C d : Nat) := C * (logScale n)^d

theorem factor_pos (n C d : Nat) (c : C > 0) : 0 < factor n C d :=
  Nat.mul_pos c (Nat.pow_pos (by unfold logScale; omega))

theorem square_factor (n C d : Nat) :
    (8*C^2) * (logScale n)^(d+d) = 8 * (factor n C d)^2 := by
  unfold factor
  rw [Nat.mul_pow,Nat.pow_add,Nat.pow_two ((logScale n)^d)]
  ac_rfl

theorem linear {t n C d : Nat} (c : 0 < C)
    (bill : t ≤ factor n C d * (radius n)^2) :
    bound n 1 1 (8*C^2) (d+d) t := by
  unfold bound
  simp only [Nat.pow_one,square_factor]
  have k := factor_pos n C d c
  have f : factor n C d ≤ (factor n C d)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ k
  have le := Nat.mul_le_mul f (square n).2
  have re : factor n C d ^ 2 * (4 * (n + 2)) = 4 * factor n C d ^ 2 * (n + 2) := by ac_rfl
  rw [re] at le
  exact Nat.le_trans bill (Nat.le_trans le (Nat.mul_le_mul_right _ (by omega)))

def allowance (n C d : Nat) := 4 * (factor n C d)^2 * radius n

theorem half {t n C d : Nat} (bill : t ≤ allowance n C d) :
    bound n 1 2 (8*C^2) (d+d) t := by
  unfold bound
  rw [square_factor,Nat.pow_one]
  have p := Nat.pow_le_pow_left bill 2
  unfold allowance at p
  rw [Nat.mul_pow] at p
  refine Nat.le_trans p (Nat.le_trans (Nat.mul_le_mul_left _ (square n).2) ?_)
  rw [Nat.mul_pow,Nat.mul_pow]
  have eq : 4^2*(factor n C d ^ 2)^2*(4*(n+2)) =
      8^2*(factor n C d ^ 2)^2*(n+2) := by
    rw [← Nat.mul_assoc, Nat.mul_right_comm (4^2)]
  exact Nat.le_of_eq eq

structure Meter where
  age : Nat
  distance : Nat

def potential (R K : Nat) (s : Meter) := K*R*(s.age+2*s.distance)

/-- With F rotations, 1+F patches arrive. A rebuild consumes R patches.
A normalization step need not be performed for free. The distance budget
includes its actual cost in the supplied inequality. -/
structure Bill (R K : Nat) (before after : Meter) (t : Nat) : Prop where
  paid : ∃ flips rebuilds,
    flips + after.distance ≤ before.distance + K ∧
    rebuilds*R + after.age ≤ before.age + 1 + flips ∧
    t ≤ K*R*(1 + flips + rebuilds*R)

theorem amortize {R K t : Nat} {s u : Meter} (h : Bill R K s u t) (k : 0 < K) :
    t + potential R K u ≤ potential R K s + 4*K^2*R := by
  obtain ⟨f,b,emb,rebuild,time⟩ := h.paid
  have units : (1+f+b*R) + (u.age+2*u.distance) ≤ (s.age+2*s.distance) + 4*K := by omega
  unfold potential
  have le := Nat.mul_le_mul_left (K*R) units
  rw [Nat.mul_add,Nat.mul_add (K*R) (s.age+2*s.distance)] at le
  have re : K*R*(4*K) = 4*K^2*R := by rw [Nat.pow_two]; ac_rfl
  rw [re] at le
  exact Nat.le_trans (Nat.add_le_add_right time _) le

theorem ask {R K t : Nat} (work : t ≤ K*R) (k : 0 < K) :
    t ≤ 4*K^2*R := by
  have f : K ≤ K^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ k
  exact Nat.le_trans work (Nat.mul_le_mul_right R (by omega))

inductive Schedule (R K : Nat) : Meter → List Nat → Meter → Prop
  | nil (u) : Schedule R K u [] u
  | more {s t u n L} : Bill R K s t n → Schedule R K t L u → Schedule R K s (n::L) u

theorem prefix_cost {R K : Nat} {l : List Nat} {s u : Meter} (k : 0 < K)
    (h : Schedule R K s l u) :
    l.sum + potential R K u ≤ potential R K s + l.length * (4*K^2*R) := by
  induction h with
  | nil => simp
  | @more s t u n tail step _ ih =>
    have first := amortize step k
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

end Reach.Cost
