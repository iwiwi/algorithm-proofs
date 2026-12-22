module

public import RangeMode.TintRouting

@[expose] public section

namespace RangeMode.Tint
open Probe Packed Thin Digits Deep Fringe Ladder Meet Clip Sweep

namespace Catalog

theorem size (z : Catalog) :
    z.words ≤ z.R*4 + 2*z.p.B + z.A*(2*(z.p.B*z.p.Z^31)) +
      z.F*(33*(2^(2*z.p.d)*z.p.B)) := by
  have h₁ : rad z.p = z.p.Z^4 := by
    change 2^(2*z.p.t)*2^(2*z.p.t)=(2^z.p.t)^4
    rw [← Nat.pow_add,← Nat.pow_mul,show 2*z.p.t+2*z.p.t=z.p.t*4 by omega]
  have h₂ : extended z.p ≤ z.p.B*z.p.Z^31 := by
    rw [extended,h₁]
    apply Nat.le_trans (Nat.mul_le_mul_left _ z.p.long)
    rw [Nat.mul_left_comm,← Nat.pow_add]; exact Nat.le_refl _
  have h₃ : z.p.big ≤ z.p.B*z.p.Z^31 :=
    Nat.le_trans z.p.long (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right z.p.zp (by decide)))
  have := Nat.mul_le_mul_left z.A h₂
  have := Nat.mul_le_mul_left z.A h₃
  have := z.p.count_le
  rw [words,Awords,Bwords,Fwords,Kit.smallCap,Nat.mul_left_comm z.A 2]; omega

/-- Simultaneous compact third-list intersection, including arbitrary
additive offsets on the second list of each request. The same
table is valid for all listed requests in any online order. -/
theorem scheduled (z : Catalog) {L l : Nat} (h : Range z.p z.R L)
    (hg : Register l z.p.t) (u : Family) :
    z.words ≤ z.R*4 + 2*z.p.B + z.A*(2*(z.p.B*z.p.Z^31)) +
      z.F*(33*(2^(2*z.p.d)*z.p.B)) ∧
    ∀ a, Agrees z.words a (z.write u) → ∀ i < z.R, z.Valid u i → (u.raw i).Good z.p l →
      ∀ g : Vec, let v := z.run a i g
      v.time ≤ 170000000000*z.p.B ∧
      ∀ k < z.p.span, (u.raw i).F k → (u.raw i).hit k → g k ≤ g v.val :=
  ⟨z.size,fun _ hm _ hi hv hj g => query_ok h hi hg hj hm hv g⟩

end Catalog

end RangeMode.Tint
