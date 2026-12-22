module

public import RangeMode.BandArea

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Params
set_option exponentiation.threshold 1024

theorem quartic (a : Params) : a.t*(a.w*a.t^2) ≤ a.t^4 :=
  by
    rw [show a.t^4=a.t*(a.t*a.t^2) by rw [Nat.pow_succ' (n := 3),Nat.pow_succ' (n:=2)]]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a.wt)
theorem eight {r : Nat} (hr : 8 ≤ r) : 10*r ≤ 2^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r=7
    · subst r; decide
    have := ih (by omega)
    rw [Nat.pow_succ]; omega

theorem small8 (a : Params) : a.t^8*a.t ≤ a.Z := by
  unfold Z
  rw [← Nat.pow_succ,a.eq,← Nat.pow_mul,Nat.mul_comm]
  apply Nat.pow_le_pow_right (by decide)
  have := eight a.big; omega

theorem losses (a : Params) : 2*(a.w*((a.w+4)^2*a.G^2)) ≤ a.t^8*a.G^2 := by
  have lo : 8 ≤ a.t := by have := a.slack; have := a.big; omega
  have hh : a.w+4 ≤ 2*a.t := by have := a.wt; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul a.wt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _))))
  rw [Nat.mul_pow]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right a.tp (by decide : 4 ≤ 8)))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show 8*a.t^3 ≤ a.t^4 from Nat.le_trans
    (Nat.mul_le_mul_right _ lo) (Nat.le_of_eq Nat.pow_succ'.symm)))
  rw [show (8:Nat)=2*2^2 by decide, Nat.pow_succ a.t 2]
  exact Nat.le_of_eq (by ac_rfl)

theorem waiting (a : Params) (p : Twin.Grid) (hs : p.s=a.screen) (P : Prefixes) (rev : Bool) :
    a.t^5*sumMask a.G a.G (p.step P rev).E ≤ 2*a.G^2 := by
  have h := (p.z rev).leftover P a.screen.delay
  have he : 2^a.screen.delay = a.t^8 := by
    change 2^(8*a.r) = _
    rw [a.eq,Nat.mul_comm,Nat.pow_mul]
  let e := sumMask a.G a.G (p.step P rev).E
  rw [he,← hs] at h
  change a.t^8*(p.s.z.cap*sumMask p.G p.G (p.step P rev).E) ≤ p.s.z.cap*p.G^2 + a.t^8*(2*(p.s.w*((p.s.w+4)^2*p.G^2))) at h
  unfold Twin.Grid.G Twin.Grid.a at h
  rw [hs] at h
  change a.t^8*(a.t^16*e) ≤ a.t^16*a.G^2 + a.t^8*(2*(a.w*((a.w+4)^2*a.G^2))) at h
  apply Nat.le_trans (Nat.mul_le_mul_right e (Nat.pow_le_pow_right a.tp (by decide : 5 ≤ 8)))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos a.tp : 0 < a.t^16)
  rw [Nat.mul_left_comm]
  apply Nat.le_trans h
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (a.t^8) a.losses) _)
  rw [← Nat.mul_assoc (a.t^8),← Nat.pow_add,show (8:Nat)+8=16 by decide,Nat.mul_left_comm _ 2,Nat.two_mul]
  exact Nat.le_refl _

theorem waiting_words (a : Params) (p : Twin.Grid) (hs : p.s=a.screen) (P : Prefixes) (rev : Bool) :
    a.M^2*sumMask a.G a.G (p.step P rev).E*a.t ≤ 2*a.W := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos a.tp : 0 < a.t^4)
  rw [Nat.mul_assoc (a.M^2),Nat.mul_left_comm,Nat.mul_comm _ a.t,← Nat.mul_assoc (a.t^4),← Nat.pow_succ]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (a.waiting p hs P rev))
  rw [Nat.mul_left_comm,Nat.mul_comm (a.M^2),← Nat.mul_pow,a.GQ,Nat.pow_two,a.area,
    Nat.mul_comm (a.t^4),Nat.mul_assoc 2]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a.quartic)

end Params

end RangeMode.Band
