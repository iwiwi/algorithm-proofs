module

public import RangeMode.TwinLayout

@[expose] public section

namespace RangeMode.Twin
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Params

def fine (a : Params) : Path where
  B := a.B
  q := a.Q
  t := a.t
  h := a.q-a.r-(2*a.v+a.r)
  ht := a.tp
  tabs := ⟨a.V*(a.w^2*a.t),by rw [← a.eqQ]; ac_rfl⟩

def coarse (a : Params) : Path where
  B := a.w*a.B
  q := a.V*a.w*a.t*a.t
  t := a.t
  h := a.q-a.v-a.r
  ht := a.tp
  tabs := ⟨a.V*a.w*a.t,Nat.mul_comm ..⟩

theorem qu (a : Params) : a.coarse.q*a.w = a.Q := by
  change a.V*a.w*a.t*a.t*a.w = _
  rw [← a.eqQ,Nat.pow_two a.w]; ac_rfl
theorem F (a : Params) : a.coarse.F = a.V*a.t*a.w := by
  have := a.ord
  change 2^(a.q-a.v-a.r) = _
  rw [a.eq,w,V,← Nat.pow_add,← Nat.pow_add]
  exact congrArg (fun n : Nat => 2^n) (by omega)
theorem guard (a : Params) : a.grid.D*a.coarse.F = a.Q*a.B := by
  rw [a.F,← a.eqQ,Nat.pow_two a.w]
  change a.w^2*a.slab*(a.V*a.t*a.w) = _; rw [a.first]; ac_rfl

def span (a : Params) : Ladder.Span where
  B := a.B
  u := a.w
  Q := a.Q
  z := a.coarse
  hu := a.wp
  eq := a.qu
  step := rfl

def layer (a : Params) : Level a.common where
  p := a.span
  eqB := rfl
  eqQ := a.eq_q.symm
  eqU := rfl
  guard := by rw [a.covered]; exact Nat.le_of_eq a.guard.symm

def board (a : Params) : Board where
  p := a.common
  f := a.layer
  z := a.fine
  b := a.b
  pages := a.pages
  fine := by
    rw [a.covered]; change a.Q*a.B ≤ a.sim.D*a.V
    rw [a.dim,a.v_d]; exact Nat.le_refl _
  fineB := rfl
  fineQ := a.eq_q.symm
  micro := rfl
  cells := by rw [a.eq_d,a.eq_q]; exact a.jumps

end Params

end RangeMode.Twin
