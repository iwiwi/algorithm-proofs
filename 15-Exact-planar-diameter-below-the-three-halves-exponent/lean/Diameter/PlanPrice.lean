module

public import Diameter.CallPrice
public import Diameter.Coefficient

@[expose] public section

namespace Diameter.Envelope.Plan

open Growth

variable {s : Shared} {k n Y b slots ids c t : Nat}

def overhead (bins ids slots k c : Nat) :=
  1+(2+(k+1+4)*bins)+3+(2+(fixed ids slots c+4)*bins)+5

def factor (slots k v : Nat) := (2*k+6) + perRow v slots + 2

theorem split_fee (n bins ids slots k c v : Nat) :
    fee n bins ids slots k c v =
      overhead bins ids slots k c + factor slots k v*n := by
  unfold fee overhead factor Scatter.fee
  rw [Nat.mul_comm n]
  simp only [Nat.add_mul]
  omega

theorem overhead_bound (bins : b ≤ Y) (req : Scalar (k+Y) ids 2)
    (z : slots ≤ Y) (u : TermBound (k+Y) c 200 1) :
    overhead b ids slots k c ≤ 1024 * base (k+Y) ^ 4 := by
  have := enlarged (Nat.le_add_right k Y)
  have := enlarged (Nat.le_trans bins (Nat.le_add_left Y k))
  have := enlarged (Nat.le_trans z (Nat.le_add_left Y k))
  unfold overhead fixed
  apply TermBound.fourth
  · term_count
  · decide
  decide

theorem factor_bound (v : s.buildRate t ≤ base k ^ 48 * (1+t)) :
    factor slots k (s.buildRate t) ≤ base k ^ 56 * ((1+t)*(1+slots)) := by
  have ht : 0 < 1+t := by omega
  have hs : 0 < 1+slots := by omega
  have pos := Nat.mul_pos ht hs
  have e : slots ≤ (1+t)*(1+slots) :=
    Nat.le_trans (by omega : slots ≤ 1+slots) (Nat.le_mul_of_pos_left _ ht)
  have w : s.buildRate t*slots ≤ base k ^ 48 * ((1+t)*(1+slots)) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul v (by omega)
  have : Linear k ((1+t)*(1+slots)) (s.buildRate t*slots) 48 := w
  unfold factor perRow
  rw [Nat.add_mul 20]
  apply expand
  · linear_count
  decide

theorem charge (h : s.height = k) (w : s.width < 2^k) (l : s.rankBits = k) (r : s.keyBits = k)
    (bins : b ≤ Y) (req : Scalar (k+Y) ids 2) (z : slots ≤ Y) (u : TermBound (k+Y) c 200 1) :
    fee n b ids slots k c (s.buildRate t) ≤
      1024 * base (k+Y)^4 + base k^56*((1+t)*(1+slots))*n := by
  rw [split_fee]
  exact Nat.add_le_add (overhead_bound bins req z u)
    (Nat.mul_le_mul_right _ (factor_bound (build_rate h w l r t)))

end Diameter.Envelope.Plan
