module
public import Reach.PeriodicRAM
public import Reach.ProbeBounds

@[expose] public section

/-! No input length premise is needed for the reduction. It follows from the same forbidden-minor promise as the RAM target. -/
namespace Reach.Routine
open Word Model
variable {w s n t u i j k c a b p r D : Nat} {M N : Mem} {x y : Data} {d h : Term}
variable {o : Op n} {G : Graph n} {L : List (Fin n × Fin n)}

theorem legal_records (n : Nat) : records n :=
  fun _ nd legal => Snapshot.raw_size nd legal

theorem Periodic.online (q : Periodic a b) : OnlineAmortized a b :=
  q.compile legal_records

end Reach.Routine
