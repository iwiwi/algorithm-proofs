module

public import Interval.DirectCarry

@[expose] public section

/-! Explicit accounting in blocks. One block provides logarithmic
storage and time. "scale" is used for pointwise caps. -/
namespace Interval.Direct

def scale (d n : Nat) := (d+1)*(n+1)
def rate (d : Nat) := (d+1)^2
def skew (d c : Nat) := 2*factor d*c

theorem rate_le (d : Nat) : d+1 ≤ rate d := by
  simpa [rate] using Nat.pow_le_pow_right (n := d+1)
    (Nat.succ_pos _) (show 1 ≤ 2 by decide)

theorem factor_cap {d n t : Nat} (h : t ≤ n+1) :
    factor d*t ≤ 512*scale d n := by
  rw [factor,scale,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)

theorem tree_cap {n d k c s c' v u : Nat}
    (kk : k ≤ 2*n) (len : s ≤ n)
    (before : c ≤ factor d*(n+4*n))
    (change : v+c' ≤ c + factor d * (s+k+1) + 1)
    (cost : u ≤ 2+k+v) :
    u+c' ≤ 8192*scale d n := by
  have x := (Fast.scale_le d n)
  have small : n+1 ≤ scale d n := x.2
  have line := factor_cap (d := d) (n := n) (Nat.le_refl _)
  have a := Nat.mul_le_mul_left (factor d) (show n+4*n ≤ (n+1)*5 by omega)
  have b := Nat.mul_le_mul_left (factor d) (show s+k+1 ≤ (n+1)*3 by omega)
  rw [← Nat.mul_assoc] at a b
  omega

theorem tree_cost {d k s c c' h g g' v u : Nat}
    (len : s ≤ d+2) (heightLe : h ≤ height d)
    (balance : k+g' ≤ g+2*h)
    (change : v+c' ≤ c + factor d * (s+k+1) + 1)
    (cost : u ≤ 2+k+v) :
    u+c'+skew d g' ≤ c+skew d g + 24576 * rate d := by
  have low := rate_le d
  have small : 1 ≤ factor d := by unfold factor; omega
  have key := Nat.mul_le_mul_right k small
  rw [Nat.one_mul] at key
  have pay := Nat.mul_le_mul_left (2*factor d) balance
  have lin : 1+s+4*h ≤ 27*(d+1) := by unfold height at heightLe; omega
  have line := Nat.mul_le_mul_left (factor d) lin
  have eq : factor d * (27*(d+1)) = 13824 * rate d := by
    rw [factor,rate,Nat.pow_two,Nat.mul_mul_mul_comm]
  rw [eq] at line
  rw [Nat.mul_succ,Nat.mul_add] at change
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc 2 (factor d),
    Nat.mul_left_comm (factor d) 2, Nat.mul_left_comm (factor d) 4] at pay line
  unfold skew
  rw [Nat.mul_assoc, Nat.mul_assoc 2 (factor d)]
  omega

theorem carry_cost {d s k : Nat} (len : s ≤ d+2) (size : k ≤ 1) :
    (reserve d 0+factor d)*k + 2*(s+1) ≤ 4096 * rate d := by
  have low := rate_le d
  have eq : reserve d 0 = 1024 * rate d + 2*(d+1) := by
    rw [reserve,Nat.sub_zero,Nat.mul_add,Nat.mul_comm (d+1) 2, factor, rate,Nat.pow_two]
    rw [← Nat.mul_assoc 2 512, Nat.mul_left_comm (d+1)]
  have cap := Nat.mul_le_mul_left (reserve d 0+factor d) size
  rw [Nat.mul_one] at cap
  unfold factor at *
  omega

theorem carry_cap {n d s k j : Nat} (len : s ≤ d+2) (size : k ≤ n) (base : j ≤ n) :
    2 + factor d*k + factor d*j + s*(2+k) ≤ 2048*scale d n := by
  have a := factor_cap (d := d) (n := n) (t := k) (by omega)
  have b := factor_cap (d := d) (n := n) (t := j) (by omega)
  have c := Nat.mul_le_mul (show s ≤ 2*(d+1) by omega)
    (show 2+k ≤ 2*(n+1) by omega)
  rw [Nat.mul_mul_mul_comm] at c
  have z : n+1 ≤ scale d n := (Fast.scale_le d n).2
  change _ ≤ 4*scale d n at c
  omega

end Interval.Direct
