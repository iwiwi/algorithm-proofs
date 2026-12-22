module

public import RangeMode.AgStripe

@[expose] public section

namespace RangeMode.AG
open Thin Digits Rule Bulk

variable (c : Core)

def dim := c.x+c.y+1

theorem count_bound : count c.m ≤ 2^(dim c) := by
  have h₁ : common c.m ≤ privateCount c.m :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) c.ratio
  unfold count
  have h₂ : privateCount c.m = 2^(c.x+c.y) := by rw [privateCount,c.hr,c.hc,Nat.pow_add]
  rw [dim,Nat.pow_succ]
  omega

theorem grow_bound : scale c.m ≤ 2^(3*dim c) := by
  have h₁ : c.m+1 ≤ 2^c.x :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) (Nat.le_of_eq c.hr)
  apply Nat.le_trans (Nat.mul_le_mul (show 6 ≤ 2^3 by decide) h₁)
  rw [←Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold dim; omega

theorem exp_limit (L B : Nat) : dim c*(c.product L B).depth ≤ B := by
  let J := c.rounds L B
  change dim c*(c.h*c.K J) ≤ B
  have h : dim c*c.h ≤ c.U := Nat.le_add_right _ _
  rw [←Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  rw [show c.U*c.K J=c.unit*J by unfold Core.unit Core.K; ac_rfl]
  exact (c.round_bounds L B).2.1

theorem peel_limit (L B : Nat) :
    (scale c.m)^(c.product L B).depth ≤ 2^(3*B) := by
  apply Nat.le_trans (Nat.pow_le_pow_left (grow_bound c) _)
  rw [←Nat.pow_mul,Nat.mul_assoc 3]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (exp_limit c L B))

theorem lane_limit (L B : Nat) :
    let P := c.product L B
    ((count c.m)^P.h*(scale c.m)^P.h)^P.k ≤ 2^(4*B) := by
  intro P
  have h : (count c.m)^P.depth ≤ 2^B := by
    apply Nat.le_trans (Nat.pow_le_pow_left (count_bound c) _)
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (exp_limit c L B)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,show 4*B=B+3*B by omega,Nat.pow_add]
  exact Nat.mul_le_mul h (peel_limit c L B)

theorem dense_magnitude {X Y : Matrix} (hx : Mat X 1) (hy : Mat Y 1) (L B : Nat) :
    let P := c.product L B
    SmallMem (P.build X Y) P.body (2^(7*B)) := by
  intro P
  apply product_bound hx hy
  · have he : P.d=2^B := (c.summary L B 0).2.2.1
    rw [he]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (peel_limit c L B) _))
    rw [←Nat.pow_mul,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_trans (lane_limit c L B) (Nat.pow_le_pow_right (by decide) (by omega))

theorem dense_products (a : Band.Params) (P : Prefixes) :
    SmallMem (Dense.products a.core P) (Dense.area a.core) (2^(7*a.L)) := by
  simp only [Dense.products,Dense.area]
  apply pack_small
  intro i _
  apply pack_small
  intro j _
  let x := Dense.describe a.core P
  have hl : Mat (Dense.L a.core P x i) 1 :=
    fun r k => Probe.bit_le _
  have hr : Mat (Dense.R a.core P x i j) 1 :=
    fun r k => Probe.bit_le _
  intro p hp
  apply Nat.le_trans (dense_magnitude a.c hl hr a.q (a.b+a.r+(a.v+2*a.r)) p hp)
  apply Nat.pow_le_pow_right (by decide)
  have := a.ord
  unfold Band.Params.L; omega

end RangeMode.AG
