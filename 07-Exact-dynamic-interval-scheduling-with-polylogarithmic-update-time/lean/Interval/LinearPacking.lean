module

public import Interval.Spine

@[expose] public section

namespace Interval.Retention

theorem falls {x y : Nat} (h : 2*x ≤ y) : 4*mass x ≤ 3*mass y := by
  by_cases pos : y = 0
  · have z : x = 0 := by omega
    rw [z, pos]
    decide
  have large : 256 ≤ mass y := below (by omega)
  have diff : 7*mass x ≤ 5*(mass y+1) := scale_ratio (by omega)
  omega

/-- Square-root mass allowed to one frame of width at most s. -/
def allowance (n s : Nat) : Nat := mass (2*s*(4*(2*n)))

theorem allowance_le {n s a m : Nat} (live : a ≤ 2*s) (size : m ≤ 2*n) :
    mass (a*(4*m)) ≤ allowance n s :=
  mono (Nat.mul_le_mul live (Nat.mul_le_mul_left _ size))

theorem allowance_mono (n : Nat) {s t : Nat} (h : s ≤ t) :
    allowance n s ≤ allowance n t :=
  mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))

theorem allowance_falls (n : Nat) {s t : Nat} (h : 2*s ≤ t) :
    4*allowance n s ≤ 3*allowance n t := by
  apply falls
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem diagonal (n : Nat) : allowance n n ≤ 1024*n := by
  apply mass_le
  exact Nat.le_of_eq (by grind)

/-- Oldest frame first, with an arbitrary skipped set of binary ranks.
The last two indices are the total copy weight and the total mark
capacity. The baseline will be handled separately. -/
inductive Pile (n : Nat) : (limit copy records : Nat) → Prop
  | empty (limit : Nat) : Pile n limit 0 0
  | push {m a u s t limit x k y l : Nat} : Region m a u x k →
      m ≤ 2*n → a ≤ 2*s → s ≤ limit → 2*t ≤ s →
      Pile n t y l → Pile n limit (x+y) (k+l)

theorem Pile.bound {n limit x k : Nat} (h : Pile n limit x k) :
    256*k ≤ x ∧ x ≤ 256*allowance n limit := by
  induction h with
  | empty => simp
  | @push m a u s t limit x k y l r size load cap drop _ ih =>
    have frame := r.packed
    have one := allowance_le load size
    have shrink := allowance_falls n drop
    have room := allowance_mono n cap
    constructor <;> omega

/-- All active frames including a baseline of width at most n, on a
spatial tree with tombstones and at most 2n leaves. Both summed
quantities are linear, even with a different high tree per frame. -/
theorem total_linear {n m a u x k y l : Nat}
    (base : Region m a u x k) (size : m ≤ 2*n) (load : a ≤ 2*n)
    (frames : Pile n n y l) :
    256*(k+l) ≤ x+y ∧ x+y ≤ 327680*n ∧ k+l ≤ 1280*n := by
  have frame := base.packed
  have one := allowance_le load size
  have others := frames.bound
  have last := diagonal n
  omega

end Interval.Retention
