module

public import Diameter.Growth

@[expose] public section

/-!
# Polynomial cost bounds with explicit coefficients

Keep the scalar factors for the fixed overhead of an anchor. This avoids
losing an entire power of the profile count at every addition.
-/

namespace Diameter.Growth

def TermBound (k x c d : Nat) := x ≤ c * base k ^ d

namespace TermBound

variable {k x y a b c d e : Nat}

theorem number (_h : x ≤ 1024) : TermBound k x x 0 := by simp [TermBound]

theorem scalar (h : Scalar k x d) : TermBound k x 1 d := by
  simpa only [TermBound,Scalar,Nat.one_mul] using h

theorem widen (p : TermBound k x c a) (h : a ≤ d) : TermBound k x c d :=
  Nat.le_trans p (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold base;omega) h))

theorem sum (p : TermBound k x c a) (q : TermBound k y d b) :
    TermBound k (x+y) (c+d) (max a b) := by
  rw [TermBound,Nat.add_mul]
  exact Nat.add_le_add (p.widen (Nat.le_max_left ..)) (q.widen (Nat.le_max_right ..))

theorem prod (p : TermBound k x c a) (q : TermBound k y d b) :
    TermBound k (x*y) (c*d) (a+b) := by
  rw [TermBound,Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul p q)
  exact Nat.le_of_eq (by ac_rfl)

theorem finish (p : TermBound k x c a) (h : c ≤ 1024) (l : a+1 ≤ e) :
    x ≤ base k ^ e := by
  apply Nat.le_trans p
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by unfold base;omega) l)
  rw [Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by unfold base;omega)

theorem fourth (p : TermBound k x c a) (h : c ≤ 1024) (l : a ≤ 4) :
    x ≤ 1024 * base k ^ 4 :=
  Nat.le_trans p (Nat.mul_le_mul h (Nat.pow_le_pow_right (by unfold base;omega) l))

end TermBound
end Diameter.Growth

syntax "term_count" : tactic
macro_rules
  | `(tactic| term_count) =>
  `(tactic| first
    | with_reducible assumption
    | (apply Diameter.Growth.TermBound.number; decide)
    | (apply Diameter.Growth.TermBound.scalar; with_reducible assumption)
    | (with_reducible apply Diameter.Growth.TermBound.sum <;> term_count)
    | (with_reducible apply Diameter.Growth.TermBound.prod <;> term_count))
