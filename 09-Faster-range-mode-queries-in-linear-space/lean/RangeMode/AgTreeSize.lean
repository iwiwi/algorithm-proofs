module

public import RangeMode.AgPascal

@[expose] public section

namespace RangeMode.AG
open Rule Thin Bulk

set_option exponentiation.threshold 1024

def order (a : Band.Params) := a.H.depth+1
def workSquare (a : Band.Params) := order a * order a
def costSquare (a : Band.Params) := steps (order a) (order a)
def nodesAt (a : Band.Params) := full a.H.m a.H.r a.H.c
def tall (a : Band.Params) := rows a.H.m a.H.r
def wideAt (a : Band.Params) := cols a.H.m a.H.c

variable {a : Band.Params} {t s : Nat}

theorem order_Z (a : Band.Params) : order a≤a.Z := by
  have hk := Nat.le_trans (depth_small a) a.ord
  have := a.ample; have := a.tp
  exact Nat.le_trans (by unfold order; omega : order a≤a.q+a.b) a.scope

theorem depth_pos (a : Band.Params) : 0<a.H.depth := Nat.mul_pos a.c.h_pos (k_pos a)

theorem count_N (a : Band.Params) : count a.H.m ≤ a.N :=
  Nat.le_trans (Nat.le_self_pow (Nat.ne_of_gt (depth_pos a)) (count a.c.m))
    (Nat.le_trans (count_power a) (Nat.le_trans a.dq a.QN))

theorem private_N (a : Band.Params) : privateCount a.H.m ≤ a.N :=
  Nat.le_trans (Nat.le_add_right ..) (count_N a)

theorem common_N (a : Band.Params) : Rule.common a.H.m ≤ a.N :=
  Nat.le_trans (Nat.le_add_left ..) (count_N a)

theorem height_N (ht : t<order a) : tall a t≤a.N :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (row_pos _) (Nat.le_of_lt_succ ht)))
    (Nat.le_trans (Nat.le_of_eq (a.framed.1.trans a.GQ)) a.QN)

theorem width_N (ht : t<order a) : wideAt a t≤a.N :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (col_pos _) (Nat.le_of_lt_succ ht)))
    (Nat.le_trans (Nat.le_of_eq (a.framed.2.1.trans a.GQ)) a.QN)

theorem geom_small (ht : t<order a) : 2^t ≤ a.N :=
  Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_of_lt_succ ht)
    (Nat.le_trans (depth_small a) (inner_small a)))

theorem nodes_N (ht : t<order a) (s : Nat) : nodesAt a t s≤a.N^3 := by
  have h := full_bound a.c.ratio a.H.r a.H.c t s
  have hu := Nat.le_trans (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (Nat.pow_pos (by decide)))) h
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.le_trans hu (Nat.mul_le_mul (Nat.mul_le_mul (height_N ht) (width_N ht)) (geom_small ht))

theorem leaves_N (ht : t<order a) (s : Nat) : leaves t s≤a.N^3 := by
  have h := leaves_weighted (q:=1) (by decide) t s
  rw [Nat.one_pow,Nat.one_pow,Nat.mul_one,Nat.one_mul] at h
  apply Nat.le_trans h
  apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 1+6 ≤ 2^3) _)
  rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  exact Nat.pow_le_pow_left (geom_small ht) _

theorem square_word (a : Band.Params) : workSquare a < lim a :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul (order_Z a) (order_Z a))
    (Nat.le_of_eq (Nat.pow_two _).symm)) (small_z (by decide))

theorem square_time (a : Band.Params) : costSquare a ≤ a.Z^3 := by
  have ht := order_Z a
  have hp : 2≤a.Z := Nat.le_trans (by decide) a.wide
  apply Nat.le_trans (step_le hp ht ht a.zp)
  rw [Nat.pow_succ',Nat.pow_two]; exact Nat.le_refl _

end RangeMode.AG
