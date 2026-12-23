module

public import Convolution.Transform.Carry

@[expose] public section
set_option autoImplicit false

/-! Two shorter transforms suffice. In a child transform the offset
step doubles while the frequency is read modulo the new height. -/

namespace MSSC.Shifts

theorem reduce_frequency (h t i k z : Nat) :
    (z+i*(k%h)*t)%(h*t)=(z+i*k*t)%(h*t) := by
  rw [Nat.mul_assoc,← Nat.mul_mod_mul_right]
  conv => lhs; rw [← Nat.add_mod_mod,Nat.mul_mod_mod,Nat.add_mod_mod]
  rw [Nat.mul_assoc i k t]

theorem butterfly {h m s : Nat} (hm : (2*h)*s=m) (f : Nat → Nat → Int) (k z : Nat) :
    transform (2*h) m s f k z =
    transform h m (2*s) (fun i => f (2*i)) (k%h) z +
    transform h m (2*s) (fun i => f (2*i+1)) (k%h) ((z+k*s)%m) := by
  have em : m=h*(2*s) := by rw [← hm]; ac_rfl
  rw [Nat.mul_comm 2 h]
  unfold transform
  rw [chunks,← total_add]
  apply total_congr
  intro i _
  rw [List.range_succ,List.range_succ]
  simp only [List.range_zero,List.nil_append,total_append,total_cons,total_nil,
    Nat.add_zero,Int.add_zero,Nat.mod_add_mod,em,reduce_frequency]
  rw [Nat.mul_comm i 2]
  simp only [Nat.add_mul, Nat.one_mul]
  congr 3 <;> ac_rfl

theorem transform_bound {h m s u : Nat} {f : Nat → Nat → Int}
    (hf : ∀ i < h, ∀ z, (f i z).natAbs ≤ u) (k z : Nat) :
    (transform h m s f k z).natAbs ≤ h*u := by
  apply Nat.le_trans (abs_sum (b := u) ?_) (by simp)
  intro i hi
  exact hf i (List.mem_range.mp hi) _

end MSSC.Shifts
