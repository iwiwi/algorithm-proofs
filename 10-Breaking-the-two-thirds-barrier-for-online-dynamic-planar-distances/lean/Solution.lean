module
public import Planar.HMain

@[expose] public section

namespace Planar.SCPU.Heap
open Target

/-- For all density and weight exponents, one online device has polynomial
startup and peak word space, logarithmic address width, worst-case query
exponent 15/23, and total assignment time bounded by the initial credit B
plus A per assignment, separately from startup. B has exponent 24/23,
A has exponent 15/23 and a single assignment has cap J of exponent 17/23.
All rates allow powers of the logarithm. -/
theorem online_distances :
    ∀ density degree : Nat, ∃ (v : Device) (b h width : Nat), ∀ n, 2 ≤ n →
      let F := (n.log2+2)^h
      ∃ P B J A Q : Nat, P ≤ n^b * F ∧ wordRange P density degree n < 2^(width*(n.log2+2)) ∧
        B^23 ≤ n^24 * F^23 ∧ J^23 ≤ n^17 * F^23 ∧
        A^23 ≤ n^15 * F^23 ∧ Q^23 ≤ n^15 * F^23 ∧
        ∀ m k, m ≤ density*n → k ≤ n → ∀ g : Map n m k, spherical g →
          ∀ w : Weights m, (∀ e, w e ≤ n^degree) →
            Nonempty (Service g w v (n^degree) P B J A Q) ∧
            Guarantee g w v (n^degree) P B J A Q :=
  exact_distances

end Planar.SCPU.Heap
