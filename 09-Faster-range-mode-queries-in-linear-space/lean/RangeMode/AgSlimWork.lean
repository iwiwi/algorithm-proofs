module

public import RangeMode.AgWeights

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Rule Bulk

set_option exponentiation.threshold 1024

def tileSpan (a : Band.Params) := 2^(dim a.c*a.H.depth)
def thinWork (a : Band.Params) := a.W / a.Z^512
def productWork (a : Band.Params) := thinWork a*a.d

theorem wide_unit (c : Core) : dim c*c.h*3 ≤ c.U := by
  have h₁ := c.beta_eq c.x
  have h₂ := c.beta_eq c.y
  rw [Nat.succ_mul c.x] at h₁
  rw [Nat.succ_mul c.y] at h₂
  have h₃ : dim c*c.h ≤ c.beta c.x+c.beta c.y := by
    rw [dim,Nat.succ_mul,Nat.add_mul]
    have : c.h = 256*c.G := rfl
    omega
  have hm : 2≤c.M :=
    Nat.le_trans (Nat.add_le_add (private_pos _) (common_pos _))
      (Nat.le_self_pow (Nat.ne_of_gt c.h_pos) _)
  have he := Nat.mul_le_mul h₃ hm
  change _ ≤ dim c*c.h + _
  omega

theorem tileSpan_budget (a : Band.Params) : tileSpan a * tileSpan a * 2^a.H.k≤a.d := by
  rw [tileSpan,←Nat.pow_add,←Nat.pow_add,←a.d_eq]
  apply Nat.pow_le_pow_right (by decide)
  have hu : dim a.c*a.H.depth*3≤innerSize a := by
    change dim a.c*(a.c.h*a.c.K (periods a))*3≤_
    rw [←Nat.mul_assoc,Nat.mul_right_comm _ _ 3]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (wide_unit a.c))
    rw [show a.c.U*a.c.K (periods a) = a.c.unit*periods a by unfold Core.K Core.unit; ac_rfl]
    exact period_bound a
  have hk : a.H.k≤dim a.c*a.H.depth :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ a.c.h_pos) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  change _≤innerSize a
  omega

theorem tileSpan_pos (a : Band.Params) : 0<tileSpan a := Nat.pow_pos (by decide)

theorem tileSpan_small (a : Band.Params) : tileSpan a≤a.N :=
  Nat.pow_le_pow_right (by decide) (Nat.le_trans (h_depth _) (inner_small _))

theorem tileSpan_paths (a : Band.Params) {j : Nat} (h : j≤a.H.depth) :
    count a.H.m^j≤tileSpan a := by
  apply Nat.le_trans (Nat.pow_le_pow_left (count_bound a.c) _)
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)

theorem thin_of (a : Band.Params) {n k : Nat} (hk : k≤500)
    (hu : n*2^a.H.k≤near a 5) : n*a.Z^k≤thinWork a := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos a.zp)).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=5) a.zp)
  rw [Nat.mul_assoc n, Nat.mul_assoc n,←Nat.pow_add,←Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
    (a.power (by omega)) a.H_bound.2.2.1)) hu

theorem thin_tileSpan (a : Band.Params) {k : Nat} (hk : k≤500) :
    a.Q * tileSpan a * tileSpan a * a.Z^k ≤ thinWork a := by
  apply thin_of a hk
  rw [Nat.mul_assoc a.Q,Nat.mul_assoc a.Q]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (tileSpan_budget _))
  rw [Nat.mul_comm]
  exact Nat.le_trans (dQ a) (near_mono a (by decide))

theorem thin_body (a : Band.Params) {k : Nat} (hk : k≤500) :
    a.H.body * a.Z^k ≤ thinWork a := by
  apply thin_of a hk
  apply Nat.le_trans a.H_bound.1
  rw [Nat.mul_comm 3]
  apply Nat.le_trans (Nat.mul_le_mul (Qsq a) (Nat.le_trans (by decide) a.wide))
  rw [near,near, Nat.pow_succ _ 4,Nat.mul_assoc]
  exact Nat.le_refl _

theorem thin_W (a : Band.Params) : thinWork a ≤ a.W := Nat.div_le_self ..

theorem thin_positive (a : Band.Params) : 0<thinWork a :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.qp (tileSpan_pos _)) (tileSpan_pos _))
    (Nat.pow_pos a.zp)) (thin_tileSpan a (by decide : 1≤500))

end RangeMode.AG
