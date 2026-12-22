module
public import Reach.PollCold

@[expose] public section

/-! Word-size induction for the old overlay, including stale entries. The number of live and retired cells is bounded separately by the compiled program. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {G : I → Source} {n x y : I → Nat} {A : I → Arcs} {L : I → List Cmd}
  {u : I → Cmd} {e : I → DF.Call}

theorem valid_ledger {L' : List Cmd} (g : Source) (t : Valid g L') :
    Rails.Correct (Apex.rows g) (tags g) (mask g L') (pins g L') (period g.n)
      (eighth g.n) (height g.n+1) (permanent g).2.2 (active g L') ∧
    Rails.Retains (Apex.rows g) (tags g) (height g.n) (pins g L') (active g L') :=
  invariant (period_pos _) _ _ _ t

theorem fits_ledger (d : Quick Γ (fun i => permanent (G i))) (u : Quick Γ L)
    (n : Quick Γ (fun i => (G i).n)) (v : ∀ i, Valid (G i) (L i)) :
    bounded Γ.size (fun i => active (G i) (L i)) :=
  (cached d).retained (quick_height n).bound (make_pins d.first u).bounded
    (fun i => (valid_ledger _ (v i)).2)

theorem fits : Fits period archive := by
  let Δ := cold.atMap (Call.start (P:=period))
  have d : bounded Δ.size (fun j => permanent j.start) := fixed_cost.bounded.reindex Call.start
  have l : bounded Δ.size Call.journal := by
    apply bounded.list
    refine ⟨3,fun j x m => ?_⟩
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp m; exact op_bounded _
  have r := Ext.last (Γ:=Δ) (d.pair l)
  have z : Quick Δ (fun j => j.start.n) := cold_n.reindex _
  have s := fits_ledger (G:=Call.start) (L:=Call.journal) r.first r.second
    (z.keep _) (fun j => typed j.start j.log)
  exact d.pair s

end
end Reach.Poll
