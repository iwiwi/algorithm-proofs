module
public import Planar.Columns

@[expose] public section
namespace Planar.Cuttings
open Planar.Credit Planar.Columns

variable {R : Type} [DecidableEq R]
theorem length_of_subset {xs ys : List R} (u : xs.Nodup) (h : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  have := subset_weight xs ys (fun _ => 1) (List.nodup_iff_pairwise_ne.mp u) h
  simpa only [Planar.Credit.total_const,Nat.one_mul] using this
end Planar.Cuttings
