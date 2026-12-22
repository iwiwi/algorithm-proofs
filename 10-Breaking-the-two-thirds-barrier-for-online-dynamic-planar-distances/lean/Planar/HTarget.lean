module
public import Planar.HStream

@[expose] public section

namespace Planar.SCPU.Heap
open Target

/-- One finite uniform device for each density and maximum-weight degree.
    The same budget P pays for preprocessing and bounds the peak allocation.
    B is the one-time initial credit. J bounds a single update. A is the
    amortized update budget. Q bounds a single ordered query. -/
def Improvement : Prop :=
  ∀ density degree : Nat, ∃ (v : Device) (b h : Nat), ∀ n, 2 ≤ n →
    let F := (n.log2+2)^h
    ∃ P B J A Q : Nat, P ≤ n^b * F ∧ B^23 ≤ n^24 * F^23 ∧ J^23 ≤ n^17 * F^23 ∧
      A^23 ≤ n^15 * F^23 ∧ Q^23 ≤ n^15 * F^23 ∧
      ∀ m k, m ≤ density*n → k ≤ n → ∀ g : Map n m k, spherical g →
        ∀ w : Weights m, (∀ e, w e ≤ n^degree) →
          Nonempty (Service g w v (n^degree) P B J A Q) ∧
          Answers g w v (n^degree) P B J A Q

theorem strict : 3*15 < 2*23 ∧ 3*15*69 + 3*23 = 2*23*69 := by decide

theorem online_exact : Improvement := by
  intro D E
  obtain ⟨u⟩ := uniform D E (Nat.le_refl 50)
  obtain ⟨o⟩ := size D E
  let v : Scheme D E 50 := ⟨u,o⟩
  obtain ⟨b,r⟩ := v.device.polynomial
  refine ⟨v.device,2*b,v.h,fun n two => ?_⟩
  have q (k : Nat) : allowance n v.h k ^ 23 ≤ n^k*((n.log2+2)^v.h)^23 := by
    simpa only [Nat.one_mul] using! nominal_budget two v.h k
  have p : v.device.words n + v.device.cap n ≤ n^(2*b)*(n.log2+2)^v.h :=
    Nat.le_trans (r n) (by simpa only [Nat.one_mul] using poly_budget two b v.h)
  refine ⟨_,_,_,_,_,p,q 24,q 17,q 15,q 15,?_⟩
  intro m k sparse few g ok w l
  let a : Problem D E := ⟨n,m,k,two,sparse,few,g,ok⟩
  have z := v.service a w l
  exact ⟨⟨z⟩,z.correct⟩

end Planar.SCPU.Heap
