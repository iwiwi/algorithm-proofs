module

public import Interval.FastCounter

@[expose] public section

/-!
Peak accounting. The age a of a frame is the combined width of more
recent frames. The sum of these ages is small because the widths are
distinct increasing powers of two and the oldest frame is the epoch base.
-/
namespace Interval.Fast

def lag (a : Nat) : Frames → Nat
  | [] => 0
  | b :: bs => a + lag (a + 2^b.rank) bs

def scale (d n : Nat) : Nat := (d+1) * (n+1)

variable {d r a c n : Nat} {s : Frames} {p : Pool}

theorem factor_le (d : Nat) : factor d ≤ 82 * (d+1) := by
  unfold factor fee height
  omega

theorem scale_le (d n : Nat) : d+1 ≤ scale d n ∧ n+1 ≤ scale d n := by
  unfold scale
  constructor
  · rw [Nat.mul_succ]; omega
  · rw [Nat.succ_mul]; omega

theorem scale_factor (d n : Nat) : factor d * (n+1) ≤ 82 * scale d n := by
  unfold scale
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (factor_le d)

theorem scale_len (d n : Nat) : (d+2) * (1+n) ≤ 2 * scale d n := by
  unfold scale
  rw [← Nat.mul_assoc, Nat.add_comm 1 n]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Layout.lag_sum (l : Layout d r s) (rr : r ≤ d+1) (young : a ≤ 2^r) :
    weight s + 2^r ≤ 2^(d+1) ∨
      (lag a s + 2*2^(d+1) ≤ a + 2*weight s ∧
       s.length + 2^(d+1) ≤ weight s + 1) := by
  induction s generalizing r a with
  | nil =>
    left
    simp only [weight, Nat.zero_add]
    exact Nat.pow_le_pow_right (by decide) rr
  | cons b bs ih =>
    obtain ⟨lo, hi, _, down⟩ := l
    have pos : 0 < 2^b.rank := Nat.pow_pos (by decide)
    have widths := Nat.pow_le_pow_right (n := 2) (by decide) lo
    by_cases high : b.rank = d+1
    · have last : bs = [] := by
        cases bs with
        | nil => rfl
        | cons x xs =>
          obtain ⟨gt, bound, _⟩ := down
          omega
      subst bs
      right
      simp [weight, lag, high, Nat.add_comm]
    have next : a + 2^b.rank ≤ 2^(b.rank+1) := by rw [Nat.pow_succ]; omega
    have h := ih down (by omega) next
    rw [Nat.pow_succ 2 b.rank] at h
    simp only [weight, lag, List.length_cons]
    omega

theorem Layout.age (l : Layout d 0 s) (wt : weight s = 2^(d+1)+a) :
    lag 0 s ≤ 2*a ∧ s.length ≤ a+1 := by
  have h := l.lag_sum (Nat.zero_le _) (Nat.zero_le _)
  simp only [Nat.pow_zero] at h
  omega

theorem Chain.total (h : Chain d a s p c) :
    usage s + c ≤ 2*s.length + factor d * (p.length + 2*lag a s) := by
  induction s generalizing a p c with
  | nil => rw [h.2]; simp [usage]
  | cons b bs ih =>
    obtain ⟨_, _, f, A, cl, cb, base, perm, _, block, same⟩ := h
    have tail := ih base
    have size : b.bag.items.length + (baseOf f p).length = p.length := by
      rw [perm.length_eq, ← List.length_append]
      exact (List.filter_append_perm f p).length_eq
    rw [usage, lag, List.length_cons, ← size, same]
    unfold Space at block
    simp only [Nat.mul_add] at block tail ⊢
    omega

theorem Chain.resident (h : Chain d 0 s p c) (l : Layout d 0 s)
    (wt : weight s = 2^(d+1)+a) (age : a ≤ n) (size : p.length ≤ n) :
    usage s + c ≤ 412 * scale d n := by
  obtain ⟨lagLe, len⟩ := l.age wt
  have bill := h.total
  have cap := Nat.mul_le_mul_left (factor d)
    (show p.length + 2*lag 0 s ≤ (n+1)*5 by omega)
  rw [← Nat.mul_assoc] at cap
  have := scale_factor d n
  have := scale_le d n
  omega

end Interval.Fast
