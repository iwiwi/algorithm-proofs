module

public import RangeMode.FiberVersion

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

namespace Shared
open Rule

def plan (m t s w : Nat) (h : s ≤ t) (hw : 1 < w) (neg : Nat → Bool) : Layout where
  t := t
  s := s
  k := privateCount m
  u := common m
  w := w
  fit := h
  kp := Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  wp := hw
  hit := uses m
  label := fun _ hx => ⟨_,in_range hx (by decide : 0 < 2) (by decide : 0 < 3),
    0,by decide,0,by decide,rfl⟩
  neg := neg

theorem ratio (m : Nat) : (m+1)*common m = 8*privateCount m := by
  rw [common,privateCount,rowSize,colSize,Nat.pow_succ,Nat.pow_succ 4 m,
    show 8=2*4 by decide]; ac_rfl

theorem private_bound (m : Nat) : privateCount m ≤ 2^(4*(m+1)) := by
  unfold privateCount rowSize colSize
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_lt
    (Nat.lt_two_pow_self (n := m+1)))))
  rw [show (4:Nat) = 2^2 by decide,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- For independent entries at the full-product leaves, the two-probe
cost can exceed the entire padded length of the input tables. -/
theorem obstruction {m t s w : Nat} {h : s ≤ t} {hw : 1 < w} {neg : Nat → Bool}
    (z : Lookup (plan m t s w h hw neg).panel)
    (hr : 3*(4*(m+1)*t)+1 < 2^(t-s+1)) :
    let T := plan m t s w h hw neg
    T.slots*(m+1)^s=(8*t)^s*(privateCount m)^t ∧
    (privateCount m)^t ≤ 3*z.S := by
  refine ⟨?_,Layout.barrier z (private_bound m) hr⟩
  change t^s*(privateCount m)^(t-s)*(common m)^s*(m+1)^s=_
  rw [Nat.mul_assoc _ ((common m)^s),← Nat.mul_pow,Nat.mul_comm (common m),ratio,
    Nat.mul_pow,Nat.mul_pow]
  conv => rhs; rhs; rw [← Nat.sub_add_cancel h,Nat.pow_add]
  ac_rfl

end Shared

end RangeMode.Fiber
