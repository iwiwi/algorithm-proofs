module

public import Diameter.LightBound
public import Diameter.Growth

@[expose] public section

namespace Diameter.Growth

theorem logs {m k : Nat} (room : m < 2^k) : Scalar k (depth m) 1 := by
  by_cases zero : m = 0
  · subst m; exact Scalar.lit (by decide)
  have small : m.log2 < k := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.le_trans (Nat.pow_le_pow_right (show 0 < 2 by decide) h)
      (Nat.log2_self_le zero)
    omega
  exact Nat.le_trans (show depth m ≤ k from small) Scalar.self

theorem enlarged {m k : Nat} (enough : m ≤ k) : Scalar k m 1 :=
  Nat.le_trans enough Scalar.self

end Diameter.Growth

namespace Diameter.Envelope

open Growth

variable {s : Shared} {k n t z c G : Nat}

theorem build_limit (h : s.height = k) (w : s.width < 2^k) :
    Scalar k s.limit 16 := by
  have := logs w
  simp only [Shared.limit,Row.cmpFee,Strings.compareFee,Strings.ropeFee,h]
  apply raise
  · scalar_count
  decide

set_option maxHeartbeats 600000 in
theorem build_rate (h : s.height = k) (w : s.width < 2^k)
    (l : s.rankBits = k) (r : s.keyBits = k) (t : Nat) :
    s.buildRate t ≤ base k ^ 48 * (1+t) := by
  have pos : 0 < 1+t := by omega
  have top : t ≤ 1+t := by omega
  have d := logs w
  have f := build_limit h w
  simp only [Shared.buildRate,Range.line,rate,extra,Menu.rowRate,l,r]
  apply expand
  · linear_count
  decide

theorem ask_rate (h : s.height = k) (w : s.width < 2^k)
    (l : s.rankBits = k) (r : s.keyBits = k) (e : n < 2^k) :
    Scalar k (s.cost n) 40 := by
  have := logs e
  have := build_limit h w
  simp only [Shared.cost,Range.fee,Range.cost,l,r]
  apply raise
  · scalar_count
  decide

theorem trial_rate (h : s.height = k) (w : s.width < 2^k)
    (l : s.rankBits = k) (r : s.keyBits = k) (e : n < 2^k) (short : c ≤ 1024) :
    Choice.bill s n c k G z ≤ base k ^ 52 * (1+G+z) := by
  have pos : 0 < 1+G+z := by omega
  have a : G ≤ 1+G+z := by omega
  have b : z ≤ 1+G+z := by omega
  have d := ask_rate h w l r e
  have u : Scalar k c 1 := Scalar.lit short
  simp only [Choice.bill,Choice.rate,charge]
  apply expand
  · linear_count
  decide

end Diameter.Envelope
