module

public import RangeMode.ThinnerRow

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Row

def path (s : Row) : Path where
  B := s.u*s.B
  q := s.q
  t := s.e.t
  h := s.h
  ht := s.e.tp
  tabs := ⟨4*(zeta s.l*s.e.D),by rw [q,Nat.mul_comm]⟩

def span (s : Row) : Ladder.Span where
  B := s.B
  u := s.u
  Q := s.Q
  z := s.path
  hu := s.zp
  eq := s.qu
  step := rfl

def level (s : Row) : Level s.common where
  s := s.band
  p := s.span
  whole := decide (s.l = 0)
  same := ⟨rfl,rfl⟩
  eqB := rfl
  eqQ := s.eq_q.symm
  low := by
    change s.u*s.B*zeta s.band.l ≤ 8*s.band.D
    rw [s.D_eq,s.l_eq,← s.Bt,← s.zu]
    have h : 8*(s.B*(4*zeta s.l*s.u))=32*(s.u*s.B*zeta s.l) := by
      rw [show 32=8*4 by decide]; ac_rfl
    rw [h]; omega
  full := by
    intro hz
    rw [s.U_eq,s.D_eq,s.l_eq,of_decide_eq_true hz]; simp [zeta,Ladder.half]

end Row

namespace Params

def row (a : Params) (l : Nat) : Row := ⟨a,min l a.e.r,Nat.min_le_right _ _⟩
def layer (a : Params) (l : Nat) : Level a.common := (a.row l).level

def fine (a : Params) : Path where
  B := a.B
  q := a.Q
  t := a.e.t
  h := a.e.d
  ht := a.e.tp
  tabs := ⟨a.e.D*a.e.t,by rw [a.eqQ,Nat.mul_comm]⟩

theorem layer_cap {a : Params} {l : Nat} (hl : l ≤ a.e.r) :
    (a.layer l).F = 2^(a.e.d+a.e.r-l) := by
  change 2^(a.e.d+a.e.r-min l a.e.r) = _
  rw [Nat.min_eq_left hl]

theorem bottom (a : Params) : a.fine.F = (a.layer a.e.r).F := by
  rw [layer_cap (Nat.le_refl _),Nat.add_sub_cancel]; rfl

theorem ratio (a : Params) (l : Nat) (hl : l < a.e.r) :
    (a.layer l).F = 2*(a.layer (l+1)).F := by
  rw [layer_cap (Nat.le_of_lt hl),layer_cap hl,← Nat.pow_succ']
  exact congrArg (fun n : Nat => 2^n) (by omega)

theorem spacing (a : Params) (l : Nat) :
    4*((a.layer 0).p.u*a.common.B) ≤ (a.layer l).F := by
  apply Nat.le_trans _ (a.row l).width
  have hh : 4*(a.row 0).u = a.e.t := by
    have h := (a.row 0).zu
    have hz : zeta (a.row 0).l = 1 := by change zeta (min 0 a.e.r) = 1; rw [Nat.zero_min]; rfl
    rw [hz,Nat.mul_one] at h; exact h
  change 4*((a.row 0).u*a.B) ≤ a.e.D
  rw [← Nat.mul_assoc,hh,Nat.mul_comm,a.Bt]
  exact a.D_le

end Params

end RangeMode.Thinner
