module

public import RangeMode.FiberSaving

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

namespace Shared
open Rule

theorem adaptive {m t s w : Nat} {h : s ≤ t} {hw : 1 < w} {neg : Nat → Bool}
    (z : Adaptive (plan m t s w h hw neg).panel)
    (hr : 3*(4*(m+1)*t)+1 < 2^(t-s+1))
    (hwide : size ((privateCount m)^t) (3*(4*(m+1)*t)+2) ≤ w) :
    let T := plan m t s w h hw neg
    T.slots*(m+1)^s=(8*t)^s*(privateCount m)^t ∧
    (privateCount m)^t ≤ 3*z.S := by
  refine ⟨?_,Adaptive.third z (private_bound m) hr hwide⟩
  change t^s*(privateCount m)^(t-s)*(common m)^s*(m+1)^s=_
  rw [Nat.mul_assoc _ ((common m)^s),← Nat.mul_pow,Nat.mul_comm (common m),ratio,
    Nat.mul_pow,Nat.mul_pow]
  conv => rhs; rhs; rw [← Nat.sub_add_cancel h,Nat.pow_add]
  ac_rfl

end Shared

end RangeMode.Fiber
