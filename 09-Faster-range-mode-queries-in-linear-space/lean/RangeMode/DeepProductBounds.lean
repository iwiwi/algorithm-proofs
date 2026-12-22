module

public import RangeMode.DeepMasks

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

namespace Scheme

theorem classes (e : Scheme) : e.frame.num ≤ e.Z^132 := by
  change e.Z*(2*e.M)*(2*e.M)*e.Z ≤ _
  have h : 2*e.M ≤ e.Z^65 := by
    rw [Nat.pow_succ',e.M_eq]
    exact Nat.mul_le_mul_right _ (by have := e.wide; omega)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h))
  rw [show (132:Nat) = (1+65)+65+1 by decide,Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_one]
  exact Nat.le_refl _

theorem copies (e : Scheme) : e.Z*(e.Z*e.frame.num) ≤ e.Z^134 := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e.classes))
  rw [Nat.pow_succ e.Z 133,Nat.pow_succ e.Z 132,Nat.mul_comm _ e.Z,Nat.mul_comm (e.Z^132)]
  exact Nat.le_refl _

set_option exponentiation.threshold 1024 in
theorem prod_bound (e : Scheme) :
    e.P.body*2^e.P.k ≤ e.Q*e.D+(e.Q*e.D+e.Q*e.Q) ∧
    e.P.time Frame.prodTime * 2^e.P.k ≤
      (2*Frame.prodTime+e.c.cost*(e.P.k+1))*e.D ∧
    e.Z^1024 ≤ 2^e.P.k ∧ e.P.k ≤ e.Z := by
  obtain ⟨_,_,_,hs,ht,hl,hu⟩ := e.c.summary (e.d+e.v+e.r) e.d Frame.prodTime
  refine ⟨hs,ht,?_,Nat.le_trans hu (Nat.le_trans
    (Nat.le_trans (Nat.min_le_right _ _) (by omega : e.d ≤ 2*e.d+e.u+e.v)) e.scope)⟩
  have hh : e.d < e.c.unit*(e.P.k+1) := by
    rw [Nat.min_eq_right (by omega : e.d ≤ e.d+e.v+e.r)] at hl; exact hl
  have hx : e.t*1024 < e.P.k+1 := Nat.lt_of_mul_lt_mul_left (a := e.c.unit)
    (Nat.lt_of_le_of_lt (by rw [show e.c.unit*(e.t*1024) = 1024*e.c.unit*e.t by ac_rfl]; exact e.large) hh)
  rw [Z,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option exponentiation.threshold 1024 in
theorem prod_space (e : Scheme) : e.frame.prodCells ≤ 3*e.N := by
  obtain ⟨hs,_,hk,_⟩ := e.prod_bound
  have hq := Nat.mul_le_mul_left e.Q e.DQ
  have hh : e.P.body*2^e.P.k ≤ 3*(e.N*e.Z^2) := by have := e.square; omega
  change e.Z*(e.Z*(e.frame.num*e.P.body)) ≤ _
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos e.zp : 0 < e.Z^2)
  apply Nat.le_trans _ (Nat.le_trans hh (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_right_comm _ e.P.body,Nat.mul_comm _ e.P.body]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_assoc e.Z e.Z]
  apply Nat.le_trans (Nat.mul_le_mul_right _ e.copies)
  rw [← Nat.pow_add]
  exact Nat.le_trans (e.power (by decide)) hk

theorem chunk (e : Scheme) : e.E ≤ e.B := by
  have hx : e.D ≤ e.B*e.t := by rw [e.Bt]; exact Nat.le_mul_of_pos_right _ e.sp
  apply Nat.le_of_mul_le_mul_left _ e.zp
  rw [e.ZE,Nat.mul_comm]
  exact Nat.le_trans hx (Nat.mul_le_mul_left _ e.tiny)

def charge (c : Bulk.Core) := 8192+2*c.cost

theorem product_charge (e : Scheme) :
    2*Frame.prodTime+e.c.cost*(e.P.k+1) ≤ charge e.c*e.Z := by
  have hx : e.P.k+1 ≤ 2*e.Z := by have := e.wide; have := e.prod_bound.2.2.2; omega
  have hh := Nat.mul_le_mul_left e.c.cost hx
  rw [Nat.mul_left_comm] at hh
  rw [charge,Nat.add_mul,Nat.mul_assoc 2]
  have := e.wide
  unfold Frame.prodTime; omega

set_option exponentiation.threshold 1024 in
theorem prod_cost (e : Scheme) : e.frame.num*e.P.time Frame.prodTime ≤ charge e.c*e.B := by
  obtain ⟨_,ht,hk,_⟩ := e.prod_bound
  have hh : e.D ≤ e.B*e.Z := by
    rw [← e.ZE,Nat.mul_comm]; exact Nat.mul_le_mul_right _ e.chunk
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^e.P.k)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul e.classes (Nat.le_trans ht (Nat.mul_le_mul e.product_charge hh)))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_trans
    (e.power (by decide : 132+1+1 ≤ 1024)) hk))
  rw [Nat.pow_succ e.Z (132+1),Nat.pow_succ e.Z 132]
  exact Nat.le_of_eq (by ac_rfl)

theorem classes_small (e : Scheme) : e.frame.num ≤ e.B :=
  Nat.le_trans e.classes (Nat.le_trans (e.power (by decide)) e.Bwide)

theorem billing_cost (e : Scheme) : e.frame.billingTime ≤ (charge e.c+5000)*e.B := by
  change 512+e.frame.num*(e.P.time Frame.prodTime+256)+e.E*(16+Frame.prodTime) ≤ _
  have := e.chunk
  have := e.bp
  have := e.classes_small
  have := e.prod_cost
  rw [Nat.mul_add,Nat.add_mul]
  unfold Frame.prodTime at *
  omega

theorem time_le (e : Scheme) :
    e.frame.highTime e.B+4000*e.B+3000 ≤ (400000+4*charge e.c)*e.B := by
  have hh : e.frame.p.charges ≤ 72000*e.B := e.charged
  have ht := e.billing_cost
  have := e.bp
  have := e.classes_small
  rw [Nat.add_mul] at ht
  rw [Frame.highTime,Frame.selectTime,Nat.add_mul,Nat.mul_assoc 4]
  omega

end Scheme

end RangeMode.Deep
