module
public import Reach.PollReply

@[expose] public section

/-! Install the archive and the two ordinary service routines in the history driver. The periodic reset recomputes a fresh drawing from the current planar input. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}

abbrev Request := Call period
def session := warm fits (ScalePeriod scale)

theorem demand (j : Request) : (j.cmd :: j.journal).length ≤ period j.start.n := by
  rw [List.length_cons,Call.journal,List.length_map]
  exact j.age

set_option synthInstance.maxSize 1024 in
theorem prepare_call :
    Phase session Call.start (fun j => j.cmd :: j.journal) ∧
    Quick session Call.cmd ∧
    Quick session (fun j => active j.start j.journal) := by
  have r := warm_read fits (ScalePeriod scale)
  have e : Quick session (fun j => archive j.start j.log) := r.first.second.second.second
  have d : Quick session Call.journal := r.first.second.second.first
  have t : Quick session Call.cmd := r.second
  exact ⟨⟨r.first.second.first.first,e.first,t.cons d,fun j => typed _ (j.op::j.log),demand⟩,t,e.second⟩

theorem edit : Edit session work archive := by
  obtain ⟨q,t,z⟩ := prepare_call
  have m := transition (L:=Call.journal) (u:=Call.cmd) q t z
  exact m.on editing

theorem ask : Query session work := by
  obtain ⟨q,t,z⟩ := prepare_call
  have m := respond (L:=Call.journal) (u:=Call.cmd) q t z
  apply (m.on asking).congr
  intro j
  exact read_correct j.val j.property (period_pos _) (period_ge _) _ _

theorem service : Achieves period work archive :=
  ⟨fits,ScalePeriod scale,quick_period cold_n,cold_start,ask,edit⟩

theorem online : Model.OnlineAmortized 5 8 := achieved scale service Routine.legal_records

end
end Reach.Poll
