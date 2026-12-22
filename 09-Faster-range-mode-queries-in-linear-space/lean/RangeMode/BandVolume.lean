module

public import RangeMode.BandPaths

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Params
set_option exponentiation.threshold 1024

theorem strip_space (a : Params) (A : List Nat) {i : Nat} (hi : i < a.u) :
    (a.strip i hi).layer.words A*2^i ≤ 700*a.W := by
  let z := a.strip i hi
  let P := a.common.P A
  have hb := a.scale_le (Nat.le_of_lt hi)
  have h₁ := a.course_space (Nat.le_of_lt hi)
  have h₂ := Nat.le_trans (Nat.mul_le_mul_left _ hb) a.menu
  have h₃ := Nat.le_trans (Nat.mul_le_mul_left _ hb) a.screen_size
  have h₄ : z.cat.words*2^i ≤ 74*a.W := a.area_one hi
  have h₅ := Nat.le_trans (Nat.mul_le_mul_left _ hb) a.library.2
  have h₆ := Nat.le_trans (Nat.mul_le_mul_left _ hb) a.scaleD
  have h₇ := Nat.le_trans (Nat.mul_le_mul_left _ hb) (a.extra_space z.grid rfl P)
  change ((a.course i).lc+((a.G*a.B+(a.screen.words+
    ((4*z.cat.words+4*z.cat.words)+(a.grid.patchSize+a.grid.patchSize))))+
      (Dense.words a.core+z.grid.extra P)))*2^i ≤ _
  simp only [Nat.add_mul,Nat.mul_assoc 4]; omega

theorem layers (a : Params) (A : List Nat) {i : Nat} (hi : i ≤ a.u) :
    (a.level i).words A*2^i ≤ 700*a.W := by
  rcases Nat.eq_or_lt_of_le hi with h|h
  · subst i; rw [a.last_eq]; have := a.last_space A; omega
  rw [level,dite_eq_left h]; exact a.strip_space A h

theorem geometric {n W : Nat} {f : Nat → Nat} (h : ∀ i < n, f i*2^i ≤ W) :
    total n f ≤ 2*W := by
  induction n generalizing f with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hh : total n (fun i => 2*f (i+1)) ≤ 2*W := by
      apply ih
      intro i hi
      have hv := h (i+1) (Nat.succ_lt_succ hi)
      rw [Nat.pow_succ',Nat.mul_left_comm,← Nat.mul_assoc] at hv; exact hv
    rw [total_scale] at hh
    have hx := h 0 (Nat.succ_pos _)
    rw [Nat.pow_zero,Nat.mul_one] at hx
    rw [Duo.total_shift]; omega

theorem stack_space (a : Params) (A : List Nat) : a.stack.volume A ≤ 1401*a.W := by
  have hh := geometric (n := a.u+1) (f := fun i => (a.level i).words A)
    (fun i hi => a.layers A (Nat.le_of_lt_succ hi))
  have := Nat.le_trans a.many (Nat.le_trans a.tiny (Nat.le_trans a.zB (Nat.le_trans a.BQ a.QW)))
  change a.u+1+total (a.u+1) (fun i => (a.level i).words A) ≤ _; omega

end Params

end RangeMode.Band
