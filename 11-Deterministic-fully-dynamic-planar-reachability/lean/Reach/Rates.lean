module
public import Reach.Requests

@[expose] public section

/-! Number of visits across the entire list of nonempty
slices. It is measured separately from the arc payload. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat}

theorem assigned (g : Drawn c T E) (h : Cert E (graph l) T) :
    ∀ z, z ∈ instructions c l → Fits c z := by
  intro z m
  have r := (List.mem_filter.mp m).1
  simp only [raw,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with (r|r)|rfl|rfl
  · exact (side_cost g h _).1 _ r
  · exact (side_cost g h _).1 _ r
  · exact over_correct _ _ _
  exact over_correct _ _ _

def visitsAt (m : Nat) := (8*m.log2+16)*(3*m)+m

theorem sum_tries (L M : List Record) :
    tries (L++M) = tries L + tries M := by simp [tries]

theorem attempt_bound (g : Drawn c T E) (h : Cert E (graph l) T) :
    tries (instructions c l) ≤ visitsAt (total c) := by
  have part (u) : tries (side c l u) ≤ (8*(total c).log2+16)*(3*c.len u) :=
    Nat.le_trans (side_cost g h u).2
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (lg_mono (each_part c u))) _))
  have z := Nat.add_le_add (part false) (part true)
  rw [← Nat.mul_add,← Nat.mul_add] at z
  have step : tries (instructions c l) ≤ tries (raw c l) := filter_cost _ _ _
  apply Nat.le_trans step
  rw [raw,sum_tries,sum_tries]
  have two : tries [over c l false,over c l true] = total c := by
    simp [tries,request,over,total,Nat.add_comm]
  rw [two]
  exact Nat.add_le_add_right z _

end Reach.Code
