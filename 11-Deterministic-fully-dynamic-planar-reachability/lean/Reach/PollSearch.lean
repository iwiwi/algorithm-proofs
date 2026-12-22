module
public import Reach.PollAdvance

@[expose] public section

/-! Assemble the actual query graph from the light frontier and the surviving new arcs, with output lengths charged before the search. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {G : I → Source} {n x y : I → Nat} {A : I → Arcs} {L : I → List Cmd}
  {u : I → Cmd} {e : I → DF.Call}

def reduced (g : Source) (L : List Cmd) :=
  graph g L (period g.n) (period g.n) (eighth g.n) (height g.n)
    (permanent g).2.2 (active g L)
def inspect (g : Source) (L : List Cmd) := reduced g L ++ placed g L

theorem combine {E F : I → Arcs} {w : I → Nat} (m : Makes Γ E w) (e : Makes Γ F w)
    (t : Soft Γ (fun i => (E i).length) w) :
    Makes Γ (fun i => E i ++ F i) w := by
  apply (m.pair e).join
  intro J Δ π p a
  exact (a.first.append a.second).slow (Soft.reindex p t)

namespace Prepared
variable (q : Prepared Γ G L)
include q

theorem survey :
    Rails.Survey Γ (fun i => Apex.rows (G i)) (fun i => tags (G i))
      (fun i => period (G i).n) (fun i => period (G i).n)
      (fun i => eighth (G i).n) (fun i => height (G i).n)
      (fun i => pins (G i) (L i)) := by
  refine ⟨cached q.kept,quick_period q.size,quick_eighth q.size,quick_height q.size,q.lists.first,
    q.toPhase.small,fun i => pins_live (period_pos _) (q.valid i),?_⟩
  intro i
  apply (ready (G i) (period_pos (G i).n)).root_size
  have := Apex.rows_size (G i)
  omega

theorem reduce (z : Quick Γ (fun i => active (G i) (L i))) :
    Makes Γ (fun i => reduced (G i) (L i)) (fun i => fee (G i)) ∧
    Soft Γ (fun i => (reduced (G i) (L i)).length) (fun i => fee (G i)) := by
  have s := q.toPhase.ask_cost
  obtain ⟨m,t⟩ := q.survey.expose (f:=fun i => mask (G i) (L i))
    (tiny_height q.size) (fun _ => eighth_pos _) q.kept.second.second z
    (mask_access q.kept.first q.lists.second) (fun i => (valid_ledger _ (q.valid i)).1)
    (s.bound (quick_work q.size).bound)
  exact ⟨m.slow s,t.chain s⟩

theorem assemble (z : Quick Γ (fun i => active (G i) (L i))) :
    Makes Γ (fun i => inspect (G i) (L i)) (fun i => fee (G i)) ∧
    Soft Γ (fun i => (inspect (G i) (L i)).length) (fun i => fee (G i)) := by
  obtain ⟨m,t⟩ := q.reduce z
  have h i := Nat.le_trans (q.capacity i) (period_le _)
  have e := (make_placed q.kept.first q.recent).relax (b:=fun i => fee (G i)) h
  constructor
  · exact combine m e t
  simp only [inspect,List.length_append]
  exact t.plus (Soft.point (fun i => Nat.le_trans (placed_length ..)
    (Nat.le_trans (h i) (Nat.le_succ _))))

end Prepared

end
end Reach.Poll
