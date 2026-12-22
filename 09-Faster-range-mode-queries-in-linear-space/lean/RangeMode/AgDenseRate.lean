module

public import RangeMode.AgDenseScan

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

set_option exponentiation.threshold 1024

def probeTime (a : Band.Params) := a.Z^697*a.H.time Dense.charge

theorem probe_budget (a : Band.Params) :
    Dense.classes a.core*a.groups*probeTime a ≤ Band.Params.bill a.c*a.B := by
  obtain ⟨_,ht,hk,_⟩ := a.H_bound
  rw [probeTime,←Nat.mul_assoc]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^a.H.k)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ a.copies)
    (Nat.le_trans ht (Nat.mul_le_mul a.H_charge a.small)))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ hk)
  rw [show (1024:Nat)=322+697+1+4 by decide,Nat.pow_add a.Z (322+697+1) 4,
    Nat.pow_succ a.Z (322+697),Nat.pow_add a.Z 322 697]
  exact Nat.le_of_eq (by ac_rfl)

theorem dense_rate (a : Band.Params) :
    denseBill a (probeTime a) ≤ (3+Band.Params.bill a.c)*a.B := by
  have hc := Nat.le_trans a.classes (Nat.le_trans (a.power (by decide : 130 ≤ 1024)) a.strong)
  have hg := Nat.le_trans a.copies (Nat.le_trans (a.power (by decide : 322 ≤ 1024)) a.strong)
  have hk := a.chunk
  have hp := probe_budget a
  rw [denseBill,costAt,Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_add a.groups,
    Nat.mul_one,Nat.mul_add,←Nat.mul_assoc,Nat.add_mul]
  omega

theorem Probes.linear {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
    {m : I → Mem} {x y : I → Nat} {c : Bulk.Core}
    (h : Probes e a A m x y (fun i => probeTime (a i))) (core : ∀ i, (a i).c=c)
    (s : Scalars e a) (p : Indexing e a A) (hm : Reader e m) (hx : Know e x) (hy : Know e y) :
    Eval e (fun i => (Dense.query (a i).core ((a i).common.P (A i)) (m i) (x i) (y i)).val)
      (fun i => (a i).B) := by
  apply (h.scan s p hm hx hy).atTime (3+Band.Params.bill c)
  intro i
  have hr := dense_rate (a i)
  rw [core] at hr
  rw [Nat.mul_succ]; omega

end RangeMode.AG
