module

public import RangeMode.BandLayout

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Params
set_option exponentiation.threshold 1024

def fine (a : Params) : Path where
  B := a.B
  q := a.Q
  t := a.t
  h := a.q-a.r-(a.v+2*a.r)
  ht := a.tp
  tabs := ⟨a.V*(a.w*a.t^2),by rw [← a.eqQ]; ac_rfl⟩

def freq (a : Params) (i : Nat) := 2^(a.q-a.v-a.r-2*i)
def stride (a : Params) (i : Nat) := 2^(a.r-i)
def cuts (a : Params) (i : Nat) := a.V*a.t*a.w*2^i*a.t

theorem distance (a : Params) : 8*a.u+4 ≤ a.r := a.narrow
theorem ur (a : Params) : a.u ≤ a.r := Nat.sub_le _ _
theorem plus (a : Params) : a.u+a.v=a.r := Nat.sub_add_cancel a.vr

theorem shrink (a : Params) {i : Nat} (hi : i ≤ a.u) : a.stride i*2^i=a.t := by
  have := a.ur
  rw [stride,← Nat.pow_add,Nat.sub_add_cancel (by omega),a.eq]

theorem low (a : Params) : a.stride a.u=a.w := by
  rw [stride,u,Nat.sub_sub_self a.vr]; rfl

theorem cut_eq (a : Params) {i : Nat} (hi : i ≤ a.u) : a.cuts i*a.stride i=a.Q := by
  rw [cuts,← a.eqQ,Nat.pow_two a.t]
  calc
    _ = a.V*a.t*(a.w*(a.t*(a.stride i*2^i))) := by ac_rfl
    _ = _ := by rw [a.shrink hi]

theorem freq_eq (a : Params) {i : Nat} (hi : i ≤ a.u) :
    a.freq i*2^(2*i)=a.V*a.t^2 := by
  have := a.ord
  have := a.distance
  rw [freq,V,a.eq,Nat.pow_two,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  exact congrArg (fun n : Nat => 2^n) (by omega)

theorem peak (a : Params) : a.grid.D*a.freq 0 = a.Q*a.B := by
  have h : a.freq 0=a.V*a.t^2 := by simpa using a.freq_eq (Nat.zero_le _)
  change a.w^2*a.slab*a.freq 0=_
  rw [a.first,h,← a.eqQ]; ac_rfl

theorem fall (a : Params) {i : Nat} (hi : i < a.u) : a.freq i=4*a.freq (i+1) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide) : 0 < 2^(2*i))
  rw [a.freq_eq (Nat.le_of_lt hi),← a.freq_eq hi,
    Nat.mul_succ 2,Nat.pow_add,show (4:Nat)=2^2 by decide]
  ac_rfl

theorem guard (a : Params) {i : Nat} (hi : i ≤ a.u) :
    4*(a.t*a.B) ≤ a.freq i := by
  have := a.distance
  have hh : 4*2^(2*i) ≤ a.t := by
    rw [show (4:Nat)=2^2 by decide,← Nat.pow_add,a.eq]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide) : 0 < 2^(2*i))
  rw [a.freq_eq hi,Nat.pow_two]
  apply Nat.le_trans _ (Nat.mul_le_mul a.BV (Nat.mul_le_mul_left a.t hh))
  exact Nat.le_of_eq (by ac_rfl)

def course (a : Params) (i : Nat) : Path where
  B := a.stride i*a.B
  q := a.cuts i
  t := a.t
  h := a.q-a.v-a.r-2*i
  ht := a.tp
  tabs := ⟨_,Nat.mul_comm (a.V*a.t*a.w*2^i) a.t⟩

def span (a : Params) (i : Nat) (hi : i ≤ a.u) : Ladder.Span :=
  ⟨a.B,a.stride i,a.Q,a.course i,Nat.pow_pos (by decide),a.cut_eq hi,rfl⟩

def last (a : Params) : Rim a.common :=
  ⟨a.span a.u (Nat.le_refl _),rfl,a.eq_q.symm,a.low⟩

end Params

end RangeMode.Band
