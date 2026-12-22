module

public import RangeMode.SweepSurvivors

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Screen

def Small (s : Screen) (S : Mask) := weight s.U S ≤ 9*s.w*s.B

theorem budget {s : Screen} {P : Prefixes} {g h z : Nat} {S : Mask}
    (hp : s.a.b.Monotone P) (hz : z < 4)
    (hgood : s.a.escape P g h ≤ s.B) (hs : s.Small S) :
    s.circuit.Budget (s.input P g h (s.a.cut P g h z) S) s.B := by
  have hl := survivors hp (i := 0) (by exact Nat.zero_lt_one) hz hgood S
  have hu := Nat.le_mul_of_pos_right s.B s.wp
  refine ⟨s.bp,s.bp,?_,by exact Nat.le_trans hl (by omega)⟩
  intro i hi
  change (3*s.n i*s.w + weight s.U ((s.input P g h (s.a.cut P g h z) S).keep i))*2^(i/2)
    ≤ 192*s.B*s.w
  have hh : i ≤ 1 := hi
  rw [show i/2 = 0 by omega,Nat.pow_zero,Nat.mul_one,Nat.mul_assoc 192]
  rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
  · change 3*(2*s.B)*s.w + weight s.U S ≤ _
    rw [Nat.mul_assoc 3,Nat.mul_assoc 2]
    unfold Small at hs
    rw [Nat.mul_assoc,Nat.mul_comm s.w] at hs
    omega
  · rw [show s.n 1=s.B from rfl,Nat.mul_assoc 3]; simp only [Nat.zero_add] at hl; omega

theorem initial_cost {s : Screen} {S : Mask} (hs : s.Small S) :
    Sift.used (s.n 0) (Sift.initial (s.shape 0) S) ≤ 32*s.B := by
  have hh := Sift.size_bound (Sift.initial_ok (s.shape 0) (s.n 0) S)
  rw [s.span_size (Nat.zero_le _)] at hh
  apply Nat.le_of_mul_le_mul_right _ s.wp
  apply Nat.le_trans hh
  change 3*(2*s.B)*s.w + weight s.U S ≤ _
  rw [Nat.mul_assoc 3,Nat.mul_assoc 2,Nat.mul_assoc 32]
  unfold Small at hs
  rw [Nat.mul_assoc,Nat.mul_comm s.w] at hs
  omega

end Screen

end RangeMode.Sweep
