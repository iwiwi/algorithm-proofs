module

public import RangeMode.LadderScale

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

namespace Scale

theorem SX (a : Scale) : a.e.S*a.e.X = a.e.t := by
  rw [Scheme.S,Scheme.X,← Nat.pow_add,a.full,← a.e.eq]

theorem XT (a : Scale) : a.e.X ≤ a.e.t :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ a.e.sp) (Nat.le_of_eq a.SX)

theorem BX (a : Scale) : a.e.B*a.e.X = a.e.D := by
  rw [← a.e.AS,Nat.mul_assoc,a.SX,a.e.AD]

theorem DF (a : Scale) : a.e.D*a.e.t = a.e.F := by rw [a.e.F_eq,Nat.mul_assoc,a.SX]

theorem size (a : Scale) : a.e.D^2*a.e.t = a.e.N := by
  rw [Nat.pow_two,Nat.mul_assoc,a.DF,a.e.volume]

theorem rate (a : Scale) : a.e.B^2*a.e.t^3 = a.e.N*a.e.S^2 := by
  rw [Nat.pow_succ a.e.t 2,← Nat.mul_assoc,← Nat.mul_pow,a.e.Bt,Nat.mul_pow,Nat.mul_right_comm,a.size]

def d (a : Scale) := 8*(a.e.D*a.e.X)
def pages (a : Scale) := 8*(a.e.A*a.e.X)*(a.e.D*a.e.X)

theorem dp (a : Scale) : 0 < a.d := Nat.mul_pos (by decide) (Nat.mul_pos a.e.dp a.e.xp)

theorem spare (a : Scale) : a.d+a.e.D ≤ a.e.Q := by
  have hd := Nat.le_mul_of_pos_right a.e.D a.e.xp
  have hx := Nat.mul_le_mul_left (a.e.D*a.e.X) a.e.ht
  rw [a.e.Q_eq,d]; omega

def p (a : Scale) : Base where
  b := a.e.frame
  B := a.e.B
  d := a.d
  bp := a.e.bp
  dp := a.dp
  dq := by rw [a.e.frame_Q]; have := a.spare; omega
  maxN := by rw [a.e.frame_Q,a.e.cover]; exact Nat.le_refl _
  wide := Nat.le_refl _

theorem slots (a : Scale) : a.pages*a.e.t*a.e.t = a.d*a.e.Q := by
  rw [pages,d,a.e.Q_eq]
  conv => rhs; lhs; rhs; lhs; rw [← a.e.AD]
  ac_rfl

theorem page_size (a : Scale) : a.pages ≤ 8*a.e.N := by
  rw [pages,← a.size,Nat.mul_assoc 8]
  apply Nat.mul_le_mul_left
  have hl : a.e.A*a.e.X ≤ a.e.D :=
    Nat.le_trans (Nat.mul_le_mul_left _ a.XT) (Nat.le_of_eq a.e.AD)
  apply Nat.le_trans (Nat.mul_le_mul hl (Nat.mul_le_mul_left a.e.D a.XT))
  rw [Nat.pow_two,Nat.mul_assoc]; exact Nat.le_refl _

end Scale

def half (l : Nat) := (l+1)/2
def zeta (l : Nat) := 2^half l
theorem zeta_pos (l : Nat) : 0 < zeta l := Nat.pow_pos (by decide)
theorem zeta_mul (l : Nat) : zeta l*2^(l/2) = 2^l := by
  rw [zeta,← Nat.pow_add,show half l+l/2=l by unfold half; omega]

theorem pattern_slack (l : Nat) : l+4 ≤ 6*zeta l := by
  have : half l < zeta l := Nat.lt_two_pow_self
  unfold half at this; omega

structure Stage extends Scale where
  l : Nat
  hl : l ≤ e.v

namespace Stage

def y (s : Stage) := s.e.v - 2 - half s.l
def u (s : Stage) := 2^s.y
def q (s : Stage) := 4*(zeta s.l*s.e.D)*s.e.t
def a (s : Stage) := 2^(s.e.r-half s.l)
def b (s : Stage) := 2^(s.e.d-s.e.r-1)
def base (s : Stage) := 2^(4+s.l)
def h (s : Stage) := s.e.d+s.e.u+s.e.v-s.l
def F (s : Stage) := 2^s.h

theorem depths (s : Stage) : 2+half s.l ≤ s.e.v := by
  have := s.hl; have := s.layers; unfold half; omega

theorem zu (s : Stage) : 4*zeta s.l*s.u = s.e.X := by
  have := s.depths
  rw [show (4:Nat)=2^2 by decide,zeta,u,← Nat.pow_add,← Nat.pow_add,y,Scheme.X,
    show 2+half s.l+(s.e.v-2-half s.l)=s.e.v by omega]

theorem zp (s : Stage) : 0 < s.u := Nat.pow_pos (by decide)
theorem qp (s : Stage) : 0 < s.q :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (zeta_pos _) s.e.dp)) s.e.tp

theorem qu (s : Stage) : s.q*s.u = s.e.Q := by
  rw [q,s.e.Q_eq,← s.zu]; ac_rfl

theorem at_eq (s : Stage) : s.a*zeta s.l = s.e.t := by
  have := s.depths; have := s.e.extra
  rw [a,zeta,← Nat.pow_add,Nat.sub_add_cancel (by omega),← s.e.eq]

theorem twice (s : Stage) : 2*s.b = s.e.A := by
  have := s.e.ample; have := s.e.small
  rw [b,← Nat.pow_succ',show (s.e.d-s.e.r-1).succ=s.e.d-s.e.r by omega]; rfl

theorem cap (s : Stage) : s.F*2^s.l = s.e.F := by
  have := s.hl
  rw [F,h,← Nat.pow_add,Nat.sub_add_cancel (by omega)]; rfl

theorem exp_le (s : Stage) : 2^s.l ≤ s.e.X := Nat.pow_le_pow_right (by decide) s.hl

end Stage

end RangeMode.Ladder
