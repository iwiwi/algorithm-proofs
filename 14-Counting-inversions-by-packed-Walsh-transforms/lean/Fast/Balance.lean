module

public import Fast.Height

@[expose] public section
namespace Fast.Tab
open Inv

def unit (i : ℕ) := 131072*(2^(3*i)*i)
def piecesPerChip (a : Inv.Scale) := a.K/unit (height a)

theorem wide_enough {i : ℕ} (hi : 64 ≤ i) : 131072*i ≤ 2^i := by
  induction i,hi using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

variable {a : Inv.Scale}

theorem unit_pos {i : ℕ} (hi : 64 ≤ i) : 0 < unit i := by
  unfold unit
  have : 0 < i := by omega
  positivity

theorem unit_fits (hi : 64 ≤ height a) : unit (height a) ≤ a.K := by
  have h0 := wide_enough hi
  have e : unit (height a) ≤ 2^(4*height a) := by
    rw [unit,show 4*height a=3*height a+height a by omega,pow_add,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ h0
  have p : 2^(4*height a)*2^(4*height a) ≤ a.K*a.K := by
    rw [← pow_add,show 4*height a+4*height a=8*height a by omega]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < height a)).trans (height_fit a)
  exact e.trans (by nlinarith)

theorem pieces_pos (hi : 64 ≤ height a) : 0 < piecesPerChip a :=
  Nat.div_pos (unit_fits hi) (unit_pos hi)

def chosen (a : Inv.Scale) (hi : 64 ≤ height a) : Slice :=
  ⟨height a,piecesPerChip a,by omega,pieces_pos hi⟩

/-- Geometric relations used in both code generation and the final time estimate. -/
structure Balanced (a : Inv.Scale) (q : Slice) : Prop where
  heightEq : q.h=height a
  high : 64 ≤ q.h
  chunksEq : q.ell=piecesPerChip a

theorem chosen_balanced (hi : 64 ≤ height a) : Balanced a (chosen a hi) := ⟨rfl,hi,rfl⟩

namespace Balanced
variable {q : Slice} (s : Balanced a q)
include s

omit s in
theorem unit_eq (q : Slice) : unit q.h*q.ell=q.D*1024 := by
  rw [unit,← q.Mpow, Slice.D, Slice.W,Slice.a]
  ring

theorem pieces : q.ell=a.K/unit q.h := by rw [s.heightEq,s.chunksEq,piecesPerChip]

theorem fits : Fits a q.field := by
  constructor
  change q.D*1024 ≤ a.K
  rw [← unit_eq q,s.pieces]
  exact Nat.mul_div_le _ _

theorem fills : a.K ≤ 262144*q.W := by
  have e : a.K < (q.ell+1)*unit q.h := by
    rw [s.pieces]
    exact (Nat.div_lt_iff_lt_mul (unit_pos s.high)).mp (Nat.lt_succ_self _)
  have h := Nat.le_mul_of_pos_right (unit q.h) q.ep
  rw [Nat.succ_mul,Nat.mul_comm q.ell,unit_eq q] at e
  rw [unit_eq q] at h
  unfold Slice.D at e h
  omega

theorem lower : q.h*q.B^4 ≤ a.K*a.K := by
  rw [q.Bpow,← pow_mul,show 2*q.h*4=8*q.h by ring,s.heightEq]
  exact height_fit a

theorem upper : a.K*a.K ≤ 512*(q.h*q.B^4) := by
  have t := height_tight a
  rw [← s.heightEq,threshold,Nat.mul_add,mul_one,pow_add] at t
  rw [q.Bpow,← pow_mul,show 2*q.h*4=8*q.h by ring]
  have h := Nat.mul_le_mul_right (2^(8*q.h)) (show q.h+1 ≤ 2*q.h by have := q.hp; omega)
  norm_num at t ⊢
  linarith

end Balanced

theorem secondary_le (a : Inv.Scale) : a.K.log2+1 ≤ 9*(height a+1) := by
  have t := height_tight a
  have e : a.K < 2^(9*(height a+1)) := by
    apply (Nat.le_mul_of_pos_right _ a.pos).trans_lt
    apply t.trans_le
    rw [threshold,show 9*(height a+1)=(height a+1)+8*(height a+1) by omega,pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  exact (Nat.log2_lt (Nat.ne_of_gt a.pos)).mpr e

theorem height_secondary (a : Inv.Scale) : 4*height a ≤ a.K.log2+1 := by
  by_cases e : height a=0
  · omega
  have hh := height_fit a
  have hk := a.K.lt_log2_self
  have eq : 2^(8*height a) < 2^((a.K.log2+1)+(a.K.log2+1)) := by
    rw [pow_add]
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero e)).trans_lt
      (hh.trans_lt (Nat.mul_lt_mul_of_lt_of_lt hk hk))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp eq
  omega

end Fast.Tab
