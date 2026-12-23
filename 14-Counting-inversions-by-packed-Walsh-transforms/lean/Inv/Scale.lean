module

public import Inv.Levels

@[expose] public section
namespace Inv

/-- Positive parameters including the bounded-size convention. -/
structure Scale where
  K : Nat
  L : Nat
  pos : 1 ≤ K
  good : (L+1)*(L+1) ≤ K+3
  stop : K+3 < (L+2)*(L+2)

def scale (n : Nat) : Scale := by
  let K := n.log2 + 1
  let t := (K+3).sqrt
  have h := Nat.lt_succ_sqrt (K+3)
  have hi : 0 < t := by
    by_cases ht : t = 0
    · change K+3 < (t+1)*(t+1) at h
      rw [ht] at h
      omega
    · omega
  refine ⟨K,t-1,by omega,?_,?_⟩
  · rw [Nat.sub_add_cancel hi]
    exact Nat.sqrt_le _
  · rw [show t-1+2 = t+1 by omega]
    exact h

namespace Scale

def N (q : Scale) := 2^q.K
def R (q : Scale) := 2^q.L
def D (q : Scale) := q.R^q.L
def T (q : Scale) := q.R^(q.L+1)
def w (q : Scale) := 16*(q.K+1)
def s (q : Scale) := 16*q.N

variable (q : Scale)

theorem lpos : 0 < q.L := by
  have h := q.stop
  have h1 := q.pos
  by_cases hz : q.L = 0
  · rw [hz] at h
    omega
  · omega

theorem LL : q.L*q.L + 2*q.L ≤ q.K+2 := by
  have h := q.good
  simp only [Nat.succ_mul, Nat.mul_succ] at h
  omega

theorem kbound : q.K ≤ q.L*q.L + 4*q.L := by
  have h := q.stop
  simp only [Nat.succ_mul, Nat.mul_succ] at h
  omega

theorem lle : q.L ≤ q.K := by
  have h := q.LL
  have hp := q.lpos
  have := Nat.le_mul_of_pos_right q.L hp
  omega

theorem sqle : q.L*q.L ≤ q.K := by
  have := q.LL
  have := q.lpos
  omega

theorem kn : q.K < q.N := Nat.lt_two_pow_self

theorem np : 1 < q.N := Nat.lt_of_le_of_lt q.pos q.kn
theorem npos : 0 < q.N := Nat.lt_trans Nat.zero_lt_one q.np

theorem rn : q.R ≤ q.N := Nat.pow_le_pow_right (by decide) q.lle

theorem rp : 1 < q.R := by
  have hp := q.lpos
  have h : q.L < q.R := Nat.lt_two_pow_self
  omega

theorem rpos : 0 < q.R := Nat.lt_trans Nat.zero_lt_one q.rp
theorem dpos : 0 < q.D := Nat.pow_pos q.rpos
theorem tpos : 0 < q.T := Nat.pow_pos q.rpos

theorem dn : q.D ≤ q.N := by
  unfold D R N
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) q.sqle

theorem table : q.R*q.T ≤ 4*q.N := by
  unfold T R N
  rw [← Nat.pow_succ', ← Nat.pow_mul, show 4 * 2^q.K = 2^(q.K+2) by
    rw [Nat.pow_add, Nat.mul_comm]]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_succ, Nat.mul_succ]
  have := q.LL
  omega

theorem tn : q.T ≤ 4*q.N :=
  Nat.le_trans (Nat.le_mul_of_pos_left q.T q.rpos) q.table

theorem maxword : 4096*q.N*q.N < 2^q.w := by
  unfold N w
  rw [show 4096 = 2^12 by decide, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem quadratic {x : Nat} (h : x ≤ 4096*q.N*q.N) : x < 2^q.w :=
  Nat.lt_of_le_of_lt h q.maxword

theorem linear {x : Nat} (h : x ≤ 4096*q.N) : x < 2^q.w :=
  q.quadratic (Nat.le_trans h (Nat.le_mul_of_pos_right _ q.npos))

theorem small {x : Nat} (h : x ≤ q.N) : x < 2^q.w :=
  q.linear (Nat.le_trans h (Nat.le_mul_of_pos_left _ (by decide)))

theorem prod {x y : Nat} (hx : x ≤ 64*q.N) (hy : y ≤ 64*q.N) :
    x*y < 2^q.w := by
  apply q.quadratic
  apply Nat.le_trans (Nat.mul_le_mul hx hy)
  rw [Nat.mul_mul_mul_comm, ← Nat.mul_assoc]
  exact Nat.le_refl _

theorem addrspace : 32*q.s ≤ 2^q.w := by
  unfold s
  exact Nat.le_of_lt (q.linear (by omega))

theorem addr {x : Nat} (h : x < q.s) : x < 2^q.w := by
  unfold s at h
  exact q.linear (by omega)

theorem shift {x : Nat} (h : x ≤ q.K) : x < q.w := by unfold w; omega

theorem lkn : q.L < q.N := Nat.lt_of_le_of_lt q.lle q.kn

theorem nbound (n : Nat) : (scale n).N ≤ 2*(n+1) := by
  by_cases hn : n = 0
  · subst n
    exact Nat.le_refl _
  · have h := Nat.log2_self_le hn
    change 2^(n.log2+1) ≤ 2*(n+1)
    rw [Nat.pow_succ]
    omega

theorem nlt (n : Nat) : n < (scale n).N := Nat.lt_log2_self

end Scale
end Inv
