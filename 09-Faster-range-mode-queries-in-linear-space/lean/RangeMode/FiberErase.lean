module

public import RangeMode.FiberResult

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

theorem cancel_digit {w y z : Nat} (hy : y < w) (hz : z < w)
    (x c : Int) (hc : c = 1 ∨ c = -1)
    (he : ((x + c*((z : Int) - y)) % w).toNat = (x % w).toNat) : z = y := by
  have hw : (w : Int) ≠ 0 := by omega
  have hu := Int.emod_nonneg (x+c*((z : Int) - y)) hw
  have hv := Int.emod_nonneg x hw
  have hx : (x+c*((z : Int)-y))%w=x%w := by omega
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show x+c*((z:Int)-y)-x=c*((z:Int)-y) by omega] at hx
  have hy' : (y : Int) % w = y := Int.emod_eq_of_lt (by omega) (by omega)
  have hz' : (z : Int) % w = z := Int.emod_eq_of_lt (by omega) (by omega)
  rcases hc with rfl|rfl
  · rw [Int.one_mul,← Int.emod_eq_emod_iff_emod_sub_eq_zero] at hx; omega
  rw [Int.neg_mul,Int.one_mul,Int.neg_sub,← Int.emod_eq_emod_iff_emod_sub_eq_zero] at hx
  omega

namespace Panel

structure Delete (p : Panel) (es D : Bag) : Prop where
  nd : D.Nodup
  len : D.length = es.length
  touch : ∀ j ∈ D, j < p.n ∧ ∃ e ∈ es, p.C e j ≠ 0
  recover : ∀ m m', p.valid m → p.valid m' →
    (∀ i < p.n, i ∉ D → m i = m' i) → (∀ e ∈ es, p.get m e = p.get m' e) →
    ∀ i < p.n, m i = m' i

theorem agree_get {p : Panel} {m m' : Data} (h : ∀ i < p.n, m i = m' i)
    (e : Nat) : p.get m e = p.get m' e := by
  unfold get value dot
  rw [sumI_congr (x := fun j => p.C e j * (m j : Int))
      (y := fun j => p.C e j * (m' j : Int)) (fun j hj => by simp only [h _ hj])]

theorem recover_unit {p : Panel} {m m' : Data} (h : p.valid m) (h' : p.valid m')
    {a j : Nat} (hj : j < p.n) (hc : p.C a j = 1 ∨ p.C a j = -1)
    (hv : ∀ i < p.n, m i = put m' j (m j) i) (he : p.get m a = p.get m' a) :
    ∀ i < p.n, m i = m' i := by
  rw [agree_get hv,get,value,update _ _ hj] at he
  have hj' := cancel_digit (h' _) (h _) (p.value m' a) _ hc he
  intro i hi
  rw [hv _ hi,hj']; by_cases h : i=j <;> simp [put,h]

end Panel

end RangeMode.Fiber
