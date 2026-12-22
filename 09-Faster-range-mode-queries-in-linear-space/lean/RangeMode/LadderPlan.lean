module

public import RangeMode.LadderCapacity

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

namespace Scale

def H (a : Scale) := a.e.c.product (a.e.d+a.e.v+a.e.r) (a.e.d+a.e.v+a.e.r)
def rawCharge (a : Scale) := 65536*a.e.t^2

theorem dimensions (a : Scale) :
    a.H.n = a.e.frame.Q ∧ a.H.w = a.e.frame.Q ∧ a.H.d = a.e.frame.Q := by
  obtain ⟨hn,hw,hd,_⟩ := a.e.c.summary (a.e.d+a.e.v+a.e.r) (a.e.d+a.e.v+a.e.r) 0
  rw [a.e.frame_Q]
  exact ⟨hn,hw,hd⟩

def plan (a : Scale) (side : Bool) : Gate.Plan where
  b := a.e.frame
  H := a.H
  n := a.dimensions.1
  w := a.dimensions.2.1
  d := a.dimensions.2.2
  side := side
  charge := a.rawCharge

end Scale

namespace Stage

theorem charged (s : Stage) : 4096*s.shape.n ≤ s.rawCharge := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ s.chunk)
  rw [← Nat.mul_assoc]; exact Nat.le_refl _

def grid (s : Stage) (side : Bool) : Subset.Grid where
  p := s.plan side
  s := s.shape
  u := s.u
  q := s.q
  positive := s.zp
  blocks := s.qp
  eqQ := s.qu.trans s.e.frame_Q.symm
  eqA := rfl
  eqT := rfl
  spare := by
    change s.d+s.e.A*s.e.t ≤ s.e.frame.Q
    rw [s.e.AD,s.e.frame_Q]
    exact s.spare

def path (s : Stage) : Path where
  B := s.u*s.e.B
  q := s.q
  t := s.e.t
  h := s.h
  ht := s.e.tp
  tabs := ⟨4*(zeta s.l*s.e.D),by rw [q,Nat.mul_comm]⟩

def span (s : Stage) : Span where
  B := s.e.B
  u := s.u
  Q := s.e.Q
  z := s.path
  hu := s.zp
  eq := s.qu
  step := rfl

def level (s : Stage) : Level s.p where
  s := s.span
  L := s.grid false
  R := s.grid true
  eqB := rfl
  eqQ := s.e.frame_Q.symm
  left := ⟨rfl,rfl,s.enough⟩
  right := ⟨rfl,rfl,s.enough⟩
  sideL := rfl
  sideR := rfl
  uL := rfl
  uR := rfl
  eqU := rfl

end Stage

namespace Scale

def row (a : Scale) (l : Nat) : Stage := ⟨a,min l a.e.v,Nat.min_le_right _ _⟩
def layer (a : Scale) (l : Nat) : Level a.p := (a.row l).level

def fine (a : Scale) : Path where
  B := a.e.B
  q := a.e.Q
  t := a.e.t
  h := a.e.d+a.e.u
  ht := a.e.tp
  tabs := ⟨a.e.D*a.e.X,by rw [a.e.Q_eq,Nat.mul_comm]⟩

theorem cap {a : Scale} {l : Nat} (hl : l ≤ a.e.v) :
    (a.layer l).F = 2^(a.e.d+a.e.u+a.e.v-l) := by
  change 2^(a.e.d+a.e.u+a.e.v-min l a.e.v) = _
  rw [Nat.min_eq_left hl]

theorem top (a : Scale) : (a.layer 0).F = a.e.F := cap (Nat.zero_le _)
theorem bottom (a : Scale) : a.fine.F = (a.layer a.e.v).F := by
  rw [cap (Nat.le_refl _),Nat.add_sub_cancel]; rfl

theorem ratio (a : Scale) (l : Nat) (hl : l < a.e.v) :
    (a.layer l).F = 2*(a.layer (l+1)).F := by
  rw [cap (Nat.le_of_lt hl),cap hl,← Nat.pow_succ']
  exact congrArg (fun n : Nat => 2^n) (by omega)

theorem spacing (a : Scale) (l : Nat) :
    4*((a.layer 0).s.u*a.p.B) ≤ (a.layer l).F := by
  apply Nat.le_trans _ (a.row l).width
  have hh : 4*(a.row 0).u = a.e.X := by
    have h := (a.row 0).zu
    have hz : zeta (a.row 0).l = 1 := by change zeta (min 0 a.e.v) = 1; rw [Nat.zero_min]; rfl
    rw [hz,Nat.mul_one] at h; exact h
  change 4*((a.row 0).u*a.e.B) ≤ a.e.D
  rw [← Nat.mul_assoc,hh,Nat.mul_comm,a.BX]
  exact Nat.le_refl _

end Scale

end RangeMode.Ladder
