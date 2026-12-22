module

public import RangeMode.BandFiltersArea

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Params
set_option exponentiation.threshold 1024

theorem constant (a : Params) {i : Nat} (hi : i ≤ 1024) : a.Z^i ≤ a.W :=
  Nat.le_trans (a.power hi) (Nat.le_trans a.strong (Nat.le_trans a.BQ a.QW))

theorem selectors (a : Params) : Contour.selWords a.t*a.t ≤ a.W := by
  change 2^(2*a.t)*a.t*a.t ≤ _
  rw [Nat.mul_comm 2,Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ a.tiny) a.tiny)
  change a.Z^2*a.Z*a.Z ≤ _
  rw [← Nat.pow_succ,← Nat.pow_succ]; exact a.constant (by decide)

theorem paths (a : Params) {z : Path} {i : Nat} (hi : i ≤ a.u)
    (ht : z.t = a.t) (hc : z.F*(z.q/a.t)*2^i ≤ a.W) :
    z.lc*2^i ≤ 7*a.W := by
  have h : Contour.rowWords (z.q/a.t) = 6*(z.q/a.t) := by unfold Contour.rowWords; omega
  rw [Path.lc,ht,h,Nat.mul_left_comm z.F,Nat.add_mul,Nat.mul_assoc 6]
  have := Nat.le_trans (Nat.mul_le_mul_left _ (a.scale_le hi)) a.selectors
  omega

theorem fine_space (a : Params) : a.fine.lc ≤ 7*a.W := by
  rw [← Nat.mul_one a.fine.lc]
  apply a.paths (Nat.zero_le a.u) rfl
  change a.V*(a.Q/a.t)*2^0 ≤ a.Q*a.V
  rw [Nat.pow_zero,Nat.mul_one,Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)

theorem rows (a : Params) {i : Nat} (hi : i ≤ a.u) :
    a.freq i*(a.cuts i/a.t)*2^i=a.W := by
  rw [cuts,Nat.mul_div_cancel _ a.tp,W,← a.eqQ]
  calc
    _ = a.freq i*(2^i*2^i)*(a.V*a.t*a.w) := by ac_rfl
    _ = _ := by
      rw [← Nat.pow_add,← Nat.two_mul,a.freq_eq hi]
      ac_rfl

theorem course_space (a : Params) {i : Nat} (hi : i ≤ a.u) :
    (a.course i).lc*2^i ≤ 7*a.W := a.paths hi rfl (Nat.le_of_eq (a.rows hi))

theorem last_space (a : Params) (A : List Nat) :
    a.last.layer.words A * 2^a.u ≤ 135*a.W := by
  have hl : 2^a.u ≤ a.stride a.u := by
    have := a.distance
    exact Nat.pow_le_pow_right (by decide) (by omega : a.u ≤ a.r-a.u)
  have ht := Nat.mul_le_mul_right a.B (Nat.mul_le_mul_left (a.cuts a.u) hl)
  rw [a.cut_eq (Nat.le_refl _),a.QB] at ht
  have h₁ : a.cuts a.u * (32*a.B)*2^a.u ≤ 32*a.W :=
    Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.mul_le_mul_left 32 (Nat.le_trans ht a.NW))
  have h₂ := a.course_space (Nat.le_refl a.u)
  have h₃ := Nat.le_trans (Nat.mul_le_mul_left _ (a.scale_le (Nat.le_refl _))) (a.common_space A)
  change ((a.course a.u).lc+(a.cuts a.u*(32*a.B)+a.common.words A))*2^a.u ≤ _
  rw [Nat.add_mul,Nat.add_mul]; omega

end Params

end RangeMode.Band
