module
public import Reach.PollPhase

@[expose] public section

/-! The verified signed bottom-up repair, applied to a real command with both endpoints. Its inputs and list of changed ports are all computed here. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {G : I → Source} {n x y : I → Nat} {A : I → Arcs} {L : I → List Cmd}
  {u : I → Cmd} {e : I → DF.Call}

variable (q : Prepared Γ G (fun i => u i :: L i))
include q

theorem repairable (t : Quick Γ u) :
    Rails.Repair Γ (fun i => Apex.rows (G i)) (fun i => tags (G i))
      (fun i => period (G i).n) (fun i => period (G i).n) (fun i => eighth (G i).n)
      (fun i => height (G i).n) (fun i => pins (G i) (u i :: L i))
      (fun i => starts (G i) (u i)) (fun i => mask (G i) (u i :: L i)) :=
  ⟨cached q.kept,quick_period q.size,quick_eighth q.size,fun _ => eighth_pos _,
    q.lists.first,q.toPhase.small,fast_starts q.kept.first t,
    mask_access q.kept.first q.lists.second,
    fun i => pins_live (period_pos _) (q.valid i),
    fun i => starts_live (period_pos _) (q.valid i)⟩

theorem advance (t : Quick Γ u) (z : Quick Γ (fun i => active (G i) (L i))) :
    Makes Γ (fun i => active (G i) (u i :: L i)) (fun i => fee (G i)) := by
  have y := (repairable q t).advance (f:=fun i => mask (G i) (L i))
    (B:=fun i => pins (G i) (L i)) q.kept.second.second z (quick_height q.size)
    (tiny_height q.size) (fun i => (valid_ledger _ (q.valid i).tail).1)
    (fun i => (valid_ledger _ (q.valid i).tail).2)
    (fun i => changed (period_pos _) (q.valid i))
  exact (y.slow q.toPhase.update_cost).congr
    (by intro i; unfold active tags; rw [ledger])

omit q in
theorem transition (v : Phase Γ G (fun i => u i :: L i))
    (t : Quick Γ u) (z : Quick Γ (fun i => active (G i) (L i))) :
    Makes Γ (fun i => snapshot (G i) (u i :: L i)) (fun i => fee (G i)) := by
  apply v.extract.join
  intro J Δ π p r
  exact ((p.get v.kept).cost _).pair (advance (v.build p r) (p.get t) (p.get z))

end
end Reach.Poll
