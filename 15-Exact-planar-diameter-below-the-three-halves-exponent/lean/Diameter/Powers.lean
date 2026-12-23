module

public import Diameter.ChainBatch

@[expose] public section

/-!
# A common integer scale for operation counts

No logarithms of real numbers are needed. Exponents are nonnegative
integers. A sum pays a full extra unit. A known factor in a denominator
can be subtracted, saturating at zero.
-/

namespace Diameter

def Power (B x d : Nat) : Prop := x ≤ B^d

namespace Power

variable {B x y a b d k : Nat}

theorem out (p : Power B x a) : x ≤ B^a := p

theorem lift (p : Power B x a) (h : 2 ≤ B) (l : a ≤ d) : Power B x d :=
  Nat.le_trans p (Nat.pow_le_pow_right (by omega) l)

theorem down (p : Power B x a) (l : y ≤ x) : Power B y a := Nat.le_trans l p

theorem cap (m : x ≤ B) : Power B x 1 := by simpa [Power] using m
theorem small (m : x ≤ 1024) (p : 1024 ≤ B) : Power B x 1 := cap (Nat.le_trans m p)
theorem exactPow : Power B (B^a) a := Nat.le_refl _

theorem add (p : Power B x a) (q : Power B y b) (h : 2 ≤ B) :
    Power B (x+y) (max a b+1) := by
  rw [Power,Nat.pow_succ]
  apply Nat.le_trans (Nat.add_le_add (p.lift h (Nat.le_max_left a b)).out
    (q.lift h (Nat.le_max_right a b)).out)
  rw [←Nat.mul_two]
  exact Nat.mul_le_mul_left _ h

theorem mul (p : Power B x a) (q : Power B y b) : Power B (x*y) (a+b) := by
  rw [Power,Nat.pow_add];exact Nat.mul_le_mul p q

theorem pow (p : Power B x a) : Power B (x^d) (a*d) := by
  rw [Power,Nat.pow_mul];exact Nat.pow_le_pow_left p _

theorem minus (p : Power B x a) : Power B (x-y) a := p.down (Nat.sub_le ..)

theorem ratio (p : Power B x a) (h : 2 ≤ B) : Power B (x/B^d) (a-d) := by
  apply Nat.div_le_of_le_mul
  rw [←Nat.pow_add]
  exact (p.lift h (by omega)).out

theorem factor (p : Power B x a) (h : 2 ≤ B) (e : B^d*y ≤ x) : Power B y (a-d) := by
  refine Nat.le_of_mul_le_mul_left (Nat.le_trans e ?_) (Nat.pow_pos (by omega))
  rw [←Nat.pow_add]
  exact (p.lift h (by omega)).out

theorem mx (p : Power B x a) (q : Power B y b) (h : 2 ≤ B) :
    Power B (max x y) (max a b) :=
  Nat.max_le.mpr ⟨p.lift h (Nat.le_max_left ..),q.lift h (Nat.le_max_right ..)⟩

theorem logarithm (p : Power B x a) (e : a ≤ B) : Power B x.log2 2 := by
  have hi := Nat.le_trans p.out (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=B))) _)
  rw [←Nat.pow_mul] at hi
  have l := Nat.le_trans (Carve.logmono hi) (Nat.le_of_eq Nat.log2_two_pow)
  rw [Power,Nat.pow_two]
  exact Nat.le_trans l (Nat.mul_le_mul_left _ e)

theorem steps (p : Power B x a) (e : a ≤ B) (h : 2 ≤ B) : Power B (depth x) 3 :=
  (p.logarithm e).add (cap (by omega)) h

end Power
end Diameter

syntax "power_count" : tactic
macro_rules
  | `(tactic| power_count) =>
  `(tactic| first
    | with_reducible assumption
    | with_reducible exact Diameter.Power.exactPow
    | (with_reducible apply Diameter.Power.small; decide; with_reducible assumption)
    | (with_reducible apply Diameter.Power.add; power_count; power_count; with_reducible assumption)
    | (with_reducible apply Diameter.Power.mul; power_count; power_count)
    | (with_reducible apply Diameter.Power.pow; power_count)
    | (with_reducible apply Diameter.Power.ratio; power_count; with_reducible assumption)
    | (with_reducible apply Diameter.Power.minus; power_count)
    | (with_reducible apply Diameter.Power.mx; power_count; power_count; with_reducible assumption)
    | (with_reducible apply Diameter.Power.steps; power_count; omega; with_reducible assumption)
    | (with_reducible apply Diameter.Power.logarithm; power_count; omega))

syntax "rank_cost" : tactic
macro_rules
  | `(tactic| rank_cost) =>
  `(tactic| (apply Diameter.Power.lift; power_count; with_reducible assumption; first | decide | omega))
