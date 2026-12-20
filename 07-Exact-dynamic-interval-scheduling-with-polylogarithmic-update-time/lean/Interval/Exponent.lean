module

public import Interval.ComparisonResources
public import Interval.Packing

@[expose] public section

/-!
An explicit capacity-only statement, with no raw time bound and no
choice of width left to the client. Time exponents use an integer
power comparison so the statement does not require a real library.
-/
namespace Interval

def byCapacity (n : Nat) (pos : 0 < n) : Params :=
  ⟨n,n.log2+1,pos,Nat.le_of_lt Nat.lt_log2_self⟩

variable {τ : Domain}

theorem answerChecks.expand {S : Type} {m : Machine S τ.T} {p : Params}
    {s : Pool τ.T} {r : Result S} {es : List (Edit τ.T)} {space limit budget : Nat}
    (h : answerChecks m p space s r budget es) (le : space ≤ limit) :
    answerChecks m p limit s r budget es := by
  induction es generalizing s r budget with
  | nil => exact ⟨h.1, Nat.le_trans h.2.1 le, h.2.2⟩
  | cons e es ih =>
    obtain ⟨ok, pk, paid, after⟩ := h
    exact ⟨ok, Nat.le_trans pk le, paid, ih after⟩

/-- One and the same deterministic machine, for every fixed power q.
The uniform bound per item has q-th power linear in capacity. -/
def PowerTarget {S : Type} (m : Machine S τ.T) (q : Nat) : Prop :=
  ∃ C : Nat, ∀ (n : Nat) (pos : 0 < n), ∃ b : Nat, b^q ≤ C*n ∧
    ∀ (s : Pool τ.T) (es : List (Edit τ.T)), Valid n s → OrderedKeys.LegalStream n s es →
      answerChecks m (byCapacity n pos) (C*(n.log2+2)^2*(n+1))
        s (m.init (byCapacity n pos) s) (b*(1+s.length+es.length)) es

theorem small_log_power (d k : Nat) (pos : 0 < k) :
    (d+2)^k ≤ (2*k)^k*2^d := by
  have coarse : d+2 ≤ (2*k)*2^(d/k) := by
    have le := Nat.mul_le_mul_left k (show d/k+1 ≤ 2^(d/k) from Nat.lt_two_pow_self)
    have h := Nat.mod_lt d pos
    have eq := Nat.mod_add_div d k
    rw [Nat.mul_succ] at le
    rw [Nat.mul_assoc 2]
    omega
  have h := Nat.pow_le_pow_left coarse k
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (d/k) k] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide) (Nat.mul_div_le d k)))

theorem OrderedKeys.ComparisonTarget.power {S : Type} {m : Machine S τ.T} {K q : Nat}
    (h : OrderedKeys.ComparisonTarget m K) (pos : 0 < q) : PowerTarget m q := by
  let C := K^q*(2*(4*q))^(4*q)
  refine ⟨C+K, ?_⟩
  intro n hn
  refine ⟨K*(n.log2+2)^4, ?_, ?_⟩
  · rw [Nat.mul_pow, ← Nat.pow_mul]
    have le := small_log_power n.log2 (4*q) (by omega)
    have cap := Nat.log2_self_le (Nat.ne_of_gt hn)
    calc
      _ ≤ K^q*((2*(4*q))^(4*q)*n) := Nat.mul_le_mul_left _ (Nat.le_trans le
              (Nat.mul_le_mul_left _ cap))
      _ = C*n := (Nat.mul_assoc ..).symm
      _ ≤ (C+K)*n := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · intro xs es valid trace
    have ok := h (byCapacity n hn) xs es valid trace
    exact answerChecks.expand ok (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

theorem exact_subpower (τ : Domain) (q : Nat) (pos : 0 < q) :
    PowerTarget (OrderedKeys.Meter.clocked τ) q :=
  (OrderedKeys.Meter.clocked_target τ).power pos

theorem exact_quarter (τ : Domain) : PowerTarget (OrderedKeys.Meter.clocked τ) 4 :=
  exact_subpower τ 4 (by decide)

end Interval
