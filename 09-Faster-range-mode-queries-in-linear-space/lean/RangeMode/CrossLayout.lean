module

public import RangeMode.CrossChoose

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

set_option exponentiation.threshold 1024

namespace Shape

def J (b : Shape) := 2^b.j
def w (b : Shape) := 2^(b.e.r-b.j)
def R (b : Shape) := 2^(20*b.e.r)

theorem wp (b : Shape) : 0 < b.w := Nat.pow_pos (by decide)
theorem jp (b : Shape) : 0 < b.J := Nat.pow_pos (by decide)
theorem jp' (b : Shape) : b.e.r ≤ b.J := b.big
theorem wJ (b : Shape) : b.w*b.J = b.e.t := by
  have := b.shift
  rw [w,J,← Nat.pow_add,Nat.sub_add_cancel (by omega),← b.e.eq]

theorem wt (b : Shape) : b.w ≤ b.e.t :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ b.jp) (Nat.le_of_eq b.wJ)

theorem XJ (b : Shape) : b.e.X*b.J^2 = b.e.t := by
  rw [Deep.Scheme.X,J,← Nat.pow_mul,← Nat.pow_add,Nat.mul_comm b.j,b.shift,b.e.eq]

theorem square (b : Shape) : b.w*b.w = b.e.X*b.e.t := by
  have := b.shift
  rw [w,← Nat.pow_add,Deep.Scheme.X,b.e.eq,← Nat.pow_add]
  exact congrArg (fun i => 2^i) (by omega)

theorem ratio (b : Shape) : b.e.Q ≤ b.e.B*b.e.t^3 := by
  have hx : b.e.X ≤ b.e.t := by
    rw [Deep.Scheme.X,b.e.eq]
    exact Nat.pow_le_pow_right (by decide) b.e.extra
  rw [b.e.Q_eq,show b.e.t^3 = b.e.t*b.e.t*b.e.t by rw [Nat.pow_succ,Nat.pow_two],
      ← Nat.mul_assoc,← Nat.mul_assoc,b.e.Bt]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ b.e.sp) hx)

theorem R_eq (b : Shape) : b.R = b.e.t^20 := by rw [R,b.e.eq,← Nat.pow_mul,Nat.mul_comm]

theorem R_big (b : Shape) : 8 ≤ b.R := by
  have := b.e.ht
  rw [b.R_eq]
  exact Nat.le_trans (show 8 ≤ b.e.t by omega)
    (Nat.le_self_pow (by decide) _)

def s (b : Shape) : Spec :=
  ⟨b.e.B,b.w,b.e.N^2,b.R,b.e.bp,b.wp,Nat.pow_pos (Nat.pow_pos (by decide)),b.R_big⟩
def p (b : Shape) : Grid :=
  ⟨b.s,b.e.D,b.e.F,b.e.d+b.e.u+b.e.v,rfl,1,by decide⟩

theorem Q_eq (b : Shape) : b.p.Q = b.e.Q := by
  change b.e.D*b.w*b.w = _
  rw [Nat.mul_assoc,b.square,b.e.Q_eq,Nat.mul_assoc]

theorem total_eq (b : Shape) : b.p.reserve = b.e.N := by
  change b.p.Q*(b.e.B*1) = _
  rw [Nat.mul_one]
  rw [b.Q_eq,b.e.cover]

theorem depth (b : Shape) : b.p.depth ≤ b.e.B := by
  rw [Grid.depth,b.total_eq,Deep.Scheme.N,Nat.log2_two_pow,Deep.Scheme.L]
  have := b.e.room; omega

theorem credit (b : Shape) : b.s.credit ≤ 84*b.e.t^7 := by
  have h : b.w*(b.w*b.w) ≤ b.e.t^3 := by
    rw [Nat.pow_succ',Nat.pow_two]
    exact Nat.mul_le_mul b.wt (Nat.mul_le_mul b.wt b.wt)
  have h' : 0 < b.e.t^3 := Nat.pow_pos b.e.tp
  have hu : b.s.U+2 ≤ 3*b.e.t^3 := by change b.w*(b.w*b.w)+2 ≤ _; omega
  have h2 : b.s.w*b.s.w ≤ b.e.t^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul b.wt b.wt
  rw [Spec.credit]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h2) hu)
  exact Nat.le_of_eq (by
    rw [show (84:Nat) = 28*3 by decide,show (7:Nat) = 2+2+3 by decide,
      Nat.pow_add,Nat.pow_add]
    ac_rfl)

theorem enough (b : Shape) : b.p.Q*b.s.credit ≤ b.s.B*b.s.R := by
  rw [b.Q_eq]
  apply Nat.le_trans (Nat.mul_le_mul b.ratio b.credit)
  rw [Nat.mul_assoc,Nat.mul_left_comm (b.e.t^3),← Nat.pow_add]
  change _ ≤ b.e.B*b.R
  rw [b.R_eq,show (20:Nat) = 10+10 from rfl,Nat.pow_add _ 10 10]
  have hp : 84 ≤ b.e.t^10 := Nat.le_trans (by decide : 84 ≤ 32^2)
    (Nat.le_trans (Nat.pow_le_pow_left b.e.ht 2)
      (Nat.pow_le_pow_right b.e.tp (by decide : 2 ≤ 10)))
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)

end Shape

end RangeMode.Cross
