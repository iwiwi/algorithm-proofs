module
public import Reach.HistoryRules
public import Reach.PeriodicBridge

@[expose] public section

/-! A specialization test for the complete driver on the original problem. A one-update phase always resets, with no spatial compression. This checks the interfaces only. -/
namespace Reach.Process
open Word Alg Model Routine
variable {I J X Y : Type} {Γ : Env I} {n k i j a b : Nat} {A U : Arcs} {L R : List Cmd}

def onePhase (_ : Nat) := 1
def smallArchive : Picture Nat := fun _ _ => 0
def fullCost (n : Nat) := n+2

theorem unit_scale : Scale 1 1 onePhase fullCost 0 := by
  constructor <;> simp [onePhase,fullCost,Alg.factor]

theorem empty_query_log (j : Call onePhase) : j.log = [] := by
  have h : j.log.length < 1 := j.age
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem direct_query (j : Call onePhase) :
    Wave.reach j.start.raw j.op.a.val j.op.b.val = j.answer := by
  apply Bool.eq_iff_iff.mpr
  have k : j.answer = true ↔ Path (applied j.start.list j.log) j.op.a j.op.b := replay_walk ..
  rw [k,empty_query_log,Wave.reach_spec,←walk_target]
  have e : Wave.arc j.start.raw = target (Word.raw j.start.list) [] :=
    funext fun _ => funext fun _ => propext (start_live ..).symm
  rw [e,List.map_nil]

theorem unit_check : Achieves onePhase fullCost smallArchive := by
  have v : Fits onePhase smallArchive := bounded.constant _ _
  have s := ScalePeriod unit_scale
  refine ⟨v,s,constant _ 1,(constant _ 0).cost _,?_,(constant _ 0).cost _⟩
  have t := query_read v s
  have q := t.first.second.first.second.reach t.second.second.first t.second.second.second
  apply (q.congr (g:=fun i => i.val.answer) (fun i => direct_query _)).slow
  refine ⟨3,fun i => ?_⟩
  let f := i.val.start
  have y := legal_records f.n f.list f.distinct f.legal
  change f.raw.length ≤ bill f.n 3 (f.n+2)
  rw [Source.raw,raw_length]
  have a := Nat.mul_le_mul_right (f.n+2+1) (Nat.pow_le_pow_left (large_log f.n) 3)
  change 8*(f.n+2+1) ≤ bill f.n 3 (f.n+2) at a
  omega

theorem driver_check : Model.OnlineAmortized 1 1 :=
  achieved unit_scale unit_check legal_records

end Reach.Process
