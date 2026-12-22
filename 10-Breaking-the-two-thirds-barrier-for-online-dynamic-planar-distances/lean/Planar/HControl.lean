module
public import Planar.HRealize

@[expose] public section

namespace Planar.SCPU.Heap

namespace State

end State

variable {K i j n : Nat} {s t : Store} {p : Cmd} {a b : State} {l : List Save} {f : Save}

theorem Saved.push (h : Saved K l) (d : f.fits K) : Saved K (f::l) := by
  intro z u;rcases List.mem_cons.mp u with rfl | v
  · exact d
  exact h _ v

theorem Path.pre (r : Path K a b n) : Inside K a := by
  induction r with
  | tick h => exact h
  | join _ _ ih _ => exact ih
theorem Path.post (r : Path K a b n) : Inside K b := by
  induction r with
  | tick _ h => exact h
  | join _ _ _ ih => exact ih

theorem Fits.frame (h : Fits K s) (i) : s.frame i ≤ K := by
  unfold Store.frame Store.left;split
  · exact (h.keys i).1
  exact Nat.zero_le _

theorem Fits.second (h : Fits K s) (i) : s.second i ≤ K := h.frame _

end Planar.SCPU.Heap
