module

public import RangeMode.AgStripWrite
public import RangeMode.AgVoteBuilder

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- Includes every layer of the original band construction.
The last layer uses direct banks. Earlier layers build all eight catalogs. -/
theorem vote_build : BuildsVotes (fun a _ => engineWork a) := by
  intro I e a A j h hj _
  apply Writes.casesLE h.lastIndex hj
  · have hf := e.on_refines (Subtype.val (p:=fun i => (a i).u≤j i))
    refine (((h.pull hf).rimWrite).resize ?_).congr ?_
    · intro i; rw [Band.Params.level,dite_eq_right (Nat.not_lt_of_le i.property)]; rfl
    intro i; rw [Band.Params.level,dite_eq_right (Nat.not_lt_of_le i.property)]
    exact fun _ _ => rfl
  have hf := e.on_refines (Subtype.val (p:=fun i => j i<(a i).u))
  refine (((h.pull hf).stripWrite (hj.pull hf) (fun i => i.property)).resize ?_).congr ?_
  · intro i; rw [Band.Params.level,dite_eq_left i.property]; rfl
  intro i; rw [Band.Params.level,dite_eq_left i.property]
  exact fun _ _ => rfl

/-- Ordinary (unaccelerated) preparation for every nonempty input. -/
theorem ordinary : Simple (fun _ => True) := simple_votes vote_build engine_cheap

end RangeMode.AG
