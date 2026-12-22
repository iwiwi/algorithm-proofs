module
public import Reach.HistoryNormal

@[expose] public section

/-! Sufficient uniform implementation obligations for a history archive. All allocations and instruction costs of the shared driver are included. -/
namespace Reach.Process
open Word Alg Model Routine
variable {I J X Y : Type} {Γ : Env I} {n k i j a b : Nat} {A U : Arcs} {L R : List Cmd}
variable {P R : Nat → Nat} [Store X] {V : Picture X}

def Achieves (P R : Nat → Nat) (V : Picture X) :=
  ∃ (v : Fits P V) (s : bounded id P),
    Quick cold (fun f => P f.n) ∧ Makes cold (fun f => V f []) coldCost ∧
    Query (warm v s) R ∧ Edit (warm v s) R V

theorem achieved (sc : Scale a b P R k) (q : Achieves P R V) (l : ∀ n, records n) :
    Model.OnlineAmortized a b := by
  obtain ⟨v,s,p,u,r,e⟩ := q
  have m (f : Source) : f.raw.length ≤ 7*f.n := by
    rw [Source.raw,raw_length]; exact l _ _ f.distinct f.legal
  exact (compiled sc v (fast_start p u) (normal sc v m r e)).compile l

theorem query_read (v : Fits P V) (s : bounded id P) :
    Quick ((warm v s).on asking)
      (fun j => (header P V j.val.start j.val.log,j.val.cmd)) :=
  (warm_read v s).on _

theorem edit_read (v : Fits P V) (s : bounded id P) :
    Quick ((warm v s).on editing)
      (fun j => (header P V j.val.start j.val.log,j.val.cmd)) :=
  (warm_read v s).on _

end Reach.Process
