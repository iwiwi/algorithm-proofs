module

public import RangeMode.WideFrame

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Wide

set_option exponentiation.threshold 1024 in
theorem prod_bound (u : Wide) :
    u.P.body*2^u.P.k ≤ u.b.e.Q*u.D+(u.b.e.Q*u.D+u.b.e.Q*u.b.e.Q) ∧
    u.P.time Frame.prodTime * 2^u.P.k ≤
      (2*Frame.prodTime+u.b.e.c.cost*(u.P.k+1))*u.D ∧
    u.b.e.Z^1024 ≤ 2^u.P.k ∧ u.P.k ≤ u.b.e.Z := by
  obtain ⟨_,_,_,hs,ht,hl,hu⟩ := u.b.e.c.summary (u.b.e.d+u.b.e.v+u.b.e.r) u.a Frame.prodTime
  refine ⟨hs,ht,?_,Nat.le_trans hu (Nat.le_trans
    (Nat.le_trans (Nat.min_le_right _ _) (by have := u.exp; omega : u.a ≤ 2*u.b.e.d+u.b.e.u+u.b.e.v)) u.b.e.scope)⟩
  have hh : u.a < u.b.e.c.unit*(u.P.k+1) := by
    rw [Nat.min_eq_right (by have := u.exp; omega : u.a ≤ u.b.e.d+u.b.e.v+u.b.e.r)] at hl; exact hl
  have hx : u.b.e.t*1024 < u.P.k+1 := Nat.lt_of_mul_lt_mul_left (a := u.b.e.c.unit)
    (Nat.lt_of_le_of_lt (by rw [show u.b.e.c.unit*(u.b.e.t*1024) = 1024*u.b.e.c.unit*u.b.e.t by ac_rfl]; exact u.big) hh)
  rw [Deep.Scheme.Z,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option exponentiation.threshold 1024 in
theorem prod_space (u : Wide) : u.frame.prodCells ≤ 3*u.b.e.N := by
  obtain ⟨hs,_,hk,_⟩ := u.prod_bound
  have hq := Nat.mul_le_mul_left u.b.e.Q (Nat.le_trans u.dl u.b.e.DQ)
  have hh : u.P.body*2^u.P.k ≤ 3*(u.b.e.N*u.b.e.Z^2) := by have := u.b.e.square; omega
  change u.b.e.Z*(u.b.e.Z*(u.frame.num*u.P.body)) ≤ _
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos u.b.e.zp : 0 < u.b.e.Z^2)
  apply Nat.le_trans _ (Nat.le_trans hh (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_right_comm _ u.P.body,Nat.mul_comm _ u.P.body]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_assoc u.b.e.Z u.b.e.Z]
  apply Nat.le_trans (Nat.mul_le_mul_right _ u.b.e.copies)
  rw [← Nat.pow_add]
  exact Nat.le_trans (u.b.e.power (by decide)) hk

theorem product_charge (u : Wide) :
    2*Frame.prodTime+u.b.e.c.cost*(u.P.k+1) ≤ Deep.Scheme.charge u.b.e.c*u.b.e.Z := by
  have hx : u.P.k+1 ≤ 2*u.b.e.Z := by have := u.b.e.wide; have := u.prod_bound.2.2.2; omega
  have hh := Nat.mul_le_mul_left u.b.e.c.cost hx
  rw [Nat.mul_left_comm] at hh
  rw [Deep.Scheme.charge,Nat.add_mul,Nat.mul_assoc 2]
  have := u.b.e.wide
  unfold Frame.prodTime; omega

set_option exponentiation.threshold 1024 in
theorem prod_cost (u : Wide) : u.frame.num*u.P.time Frame.prodTime ≤ Deep.Scheme.charge u.b.e.c*u.B := by
  obtain ⟨_,ht,hk,_⟩ := u.prod_bound
  have hh : u.D ≤ u.B*u.b.e.Z := by
    rw [← u.ZE,Nat.mul_comm]; exact Nat.mul_le_mul_right _ u.chunk
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^u.P.k)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul u.b.e.classes (Nat.le_trans ht (Nat.mul_le_mul u.product_charge hh)))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_trans
    (u.b.e.power (by decide : 132+1+1 ≤ 1024)) hk))
  rw [Nat.pow_succ u.b.e.Z (132+1),Nat.pow_succ u.b.e.Z 132]
  exact Nat.le_of_eq (by ac_rfl)

theorem classes_small (u : Wide) : u.frame.num ≤ u.B :=
  Nat.le_trans u.b.e.classes (Nat.le_trans (u.b.e.power (by decide)) u.Bwide)

theorem billing_cost (u : Wide) : u.frame.billingTime ≤ (Deep.Scheme.charge u.b.e.c+5000)*u.B := by
  change 512+u.frame.num*(u.P.time Frame.prodTime+256)+u.E*(16+Frame.prodTime) ≤ _
  have := u.chunk
  have := u.bp
  have := u.classes_small
  have := u.prod_cost
  rw [Nat.mul_add,Nat.add_mul]
  unfold Frame.prodTime at *
  omega

end Wide

end RangeMode.Cross
